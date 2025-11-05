/* app.js
   Mini voxel engine em WebGL puro, sem libs.
   Estrutura principal:
   - Mundo (chunking + geracao procedural)
   - Meshing (greedy por chunk)
   - Renderer (WebGL, atlas de texturas gerado via canvas)
   - Player (movimento, colisao AABB, pointer lock)
   - UI (hotbar, salvar/carregar)
*/

/* ================= util: ruido (perlin simples) ================= */
// Implementacao pequena de perlin 2D (valeu simplicidade)
class Perlin {
    constructor(seed=0){
      this.p = new Uint8Array(512);
      let s=seed|0;
      for(let i=0;i<256;i++) this.p[i]=i;
      // pseudo seed shuffle
      for(let i=255;i>0;i--){
        s = (s*1664525 + 1013904223) | 0;
        let r = (s >>> 0) % (i+1);
        let t = this.p[i]; this.p[i]=this.p[r]; this.p[r]=t;
      }
      for(let i=0;i<256;i++) this.p[256+i]=this.p[i];
    }
    fade(t){ return t*t*t*(t*(t*6-15)+10) }
    lerp(a,b,t){ return a + t*(b-a) }
    grad(hash,x,y){
      let h = hash & 3;
      let u = h<2 ? x : y;
      let v = h<2 ? y : x;
      return ((h&1)? -u : u) + ((h&2)? -2*v : 2*v);
    }
    noise(x,y){
      let X=Math.floor(x)&255, Y=Math.floor(y)&255;
      x-=Math.floor(x); y-=Math.floor(y);
      let u=this.fade(x), v=this.fade(y);
      let A = this.p[X]+Y, B=this.p[X+1]+Y;
      let res = this.lerp(this.lerp(this.grad(this.p[A],x,y),
                    this.grad(this.p[B],x-1,y),u),
                  this.lerp(this.grad(this.p[A+1],x,y-1),
                    this.grad(this.p[B+1],x-1,y-1),u), v);
      return res;
    }
    octaveNoise(x,y,oct=4,fall=0.5,scale=1){
      let amp=1, freq=1, sum=0, max=0;
      for(let i=0;i<oct;i++){
        sum += (this.noise(x*freq/scale, y*freq/scale)+1)*0.5 * amp;
        max += amp;
        amp *= fall; freq *= 2;
      }
      return sum / max;
    }
  }
  
  /* ================= constantes do mundo ================= */
  const CHUNK_SIZE = 16;
  const WORLD_HEIGHT = 64; // y de 0..63
  const RENDER_DISTANCE = 3; // chunks radius
  const GRAVITY = -30;
  
  /* block ids */
  const BLOCK = {
    AIR: 0,
    GRASS: 1,
    DIRT: 2,
    STONE: 3,
    WOOD: 4,
    LEAVES: 5,
    WATER: 6
  };
  const BLOCK_TRANSPARENT = new Set([BLOCK.AIR, BLOCK.LEAVES, BLOCK.WATER]);
  
  /* ================= mundo e chunks ================= */
  class Chunk {
    constructor(cx,cz){
      this.cx = cx; this.cz = cz;
      this.blocks = new Uint8Array(CHUNK_SIZE * WORLD_HEIGHT * CHUNK_SIZE);
      this.needsRemesh = true;
      this.mesh = null; // {positions, normals, uvs, indices}
      this.modified = false;
    }
    idx(x,y,z){ return (y*CHUNK_SIZE + z)*CHUNK_SIZE + x; }
    get(x,y,z){ return this.blocks[this.idx(x,y,z)]; }
    set(x,y,z,v){ this.blocks[this.idx(x,y,z)] = v; this.needsRemesh=true; this.modified=true; }
  }
  
  class World {
    constructor(seed=0){
      this.chunks = new Map(); // key "cx,cz"
      this.perlin = new Perlin(seed);
      this.seed = seed;
      this.loadFromStorage();
    }
    key(cx,cz){ return `${cx},${cz}`; }
    hasChunk(cx,cz){ return this.chunks.has(this.key(cx,cz)); }
    ensureChunk(cx,cz){
      const k = this.key(cx,cz);
      if(!this.chunks.has(k)){
        const c = new Chunk(cx,cz);
        this.generateChunk(c);
        this.chunks.set(k,c);
      }
      return this.chunks.get(k);
    }
    generateChunk(chunk){
      const {cx,cz} = chunk;
      // gerar altura com perlin fractal
      for(let x=0;x<CHUNK_SIZE;x++){
        for(let z=0;z<CHUNK_SIZE;z++){
          let wx = cx*CHUNK_SIZE + x;
          let wz = cz*CHUNK_SIZE + z;
          // base height
          let h = Math.floor(8 + 14 * this.perlin.octaveNoise(wx*0.06, wz*0.06, 4, 0.5, 1));
          // small variations
          h += Math.floor(4 * this.perlin.octaveNoise(wx*0.2, wz*0.2, 2, 0.5, 1));
          if(h < 2) h = 2;
          // fill
          for(let y=0;y<WORLD_HEIGHT;y++){
            let id = BLOCK.AIR;
            if(y <= h-1){
              if(y === h-1) id = BLOCK.GRASS;
              else if(y >= h-5) id = BLOCK.DIRT;
              else id = BLOCK.STONE;
            } else {
              // water nivel padrao
              const waterLevel = 10;
              if(y <= waterLevel) id = BLOCK.WATER;
              else id = BLOCK.AIR;
            }
            chunk.blocks[chunk.idx(x,y,z)] = id;
          }
          // simples arvores aleatorias
          if(Math.random() < 0.02 && h > 6){
            const tr = Math.floor(2 + Math.random()*2);
            for(let ty=h; ty<h+tr; ty++){
              if(ty < WORLD_HEIGHT) chunk.blocks[chunk.idx(x,ty,z)] = BLOCK.WOOD;
            }
            // folhas
            for(let lx=-2; lx<=2; lx++) for(let lz=-2; lz<=2; lz++){
              const ax = x+lx, az = z+lz;
              const ay = h+tr;
              if(ax>=0 && ax<CHUNK_SIZE && az>=0 && az<CHUNK_SIZE && ay < WORLD_HEIGHT){
                if(Math.abs(lx)+Math.abs(lz) < 4) chunk.blocks[chunk.idx(ax,ay,az)] = BLOCK.LEAVES;
              }
            }
          }
        }
      }
      chunk.needsRemesh = true;
    }
  
    // obter bloco em mundo absoluto
    getBlock(wx,wy,wz){
      if(wy<0 || wy>=WORLD_HEIGHT) return BLOCK.AIR;
      const cx = Math.floor(wx / CHUNK_SIZE);
      const cz = Math.floor(wz / CHUNK_SIZE);
      const chunk = this.ensureChunk(cx,cz);
      const lx = ((wx%CHUNK_SIZE)+CHUNK_SIZE)%CHUNK_SIZE;
      const lz = ((wz%CHUNK_SIZE)+CHUNK_SIZE)%CHUNK_SIZE;
      return chunk.get(lx,wy,lz);
    }
  
    setBlock(wx,wy,wz,id){
      if(wy<0 || wy>=WORLD_HEIGHT) return;
      const cx = Math.floor(wx / CHUNK_SIZE);
      const cz = Math.floor(wz / CHUNK_SIZE);
      const chunk = this.ensureChunk(cx,cz);
      const lx = ((wx%CHUNK_SIZE)+CHUNK_SIZE)%CHUNK_SIZE;
      const lz = ((wz%CHUNK_SIZE)+CHUNK_SIZE)%CHUNK_SIZE;
      chunk.set(lx,wy,lz,id);
      // também marcar chunks vizinhos para remesh se estiver na borda
      if(lx===0) this.ensureChunk(cx-1,cz).needsRemesh=true;
      if(lx===CHUNK_SIZE-1) this.ensureChunk(cx+1,cz).needsRemesh=true;
      if(lz===0) this.ensureChunk(cx,cz-1).needsRemesh=true;
      if(lz===CHUNK_SIZE-1) this.ensureChunk(cx,cz+1).needsRemesh=true;
    }
  
    // salvar estado: posicao modificada dos blocos e pos jogador
    saveState(player){
      // salvar apenas chunks modificados
      const data = {chunks:[], player:{px:player.pos.x,py:player.pos.y,pz:player.pos.z}};
      for(let [k,chunk] of this.chunks){
        if(chunk.modified){
          data.chunks.push({k,blocks:Array.from(chunk.blocks)});
        }
      }
      localStorage.setItem("minicraft_world", JSON.stringify(data));
      console.log("Mundo salvo");
    }
  
    loadFromStorage(){
      const raw = localStorage.getItem("minicraft_world");
      if(!raw) return;
      try {
        const data = JSON.parse(raw);
        if(data && data.chunks){
          for(let entry of data.chunks){
            const [cx,cz] = entry.k.split(",").map(Number);
            const chunk = new Chunk(cx,cz);
            chunk.blocks = Uint8Array.from(entry.blocks);
            chunk.needsRemesh = true;
            chunk.modified = true;
            this.chunks.set(entry.k,chunk);
          }
        }
      } catch(e){
        console.error("Erro ao carregar mundo:", e);
      }
    }
  }
  
  /* ================= meshing (greedy) ================= */
  /* implementacao baseada em algoritmo greedy simplificado:
     Para cada eixo, cria faces mescladas por slice.
     Retorna arrays para desenhar posicoes, uvs, normals, indices, and material per vertex.
  */
  function meshChunkGreedy(chunk, world){
    // dimensoes locais
    const sx = CHUNK_SIZE, sy = WORLD_HEIGHT, sz = CHUNK_SIZE;
    const get = (x,y,z)=> {
      if(x<0 || x>=sx || z<0 || z>=sz) {
        // perguntar mundo
        const wx = chunk.cx*CHUNK_SIZE + x;
        const wz = chunk.cz*CHUNK_SIZE + z;
        return world.getBlock(wx, y, wz);
      }
      return chunk.get(x,y,z);
    };
  
    const vertices = [];
    const normals = [];
    const uvs = [];
    const indices = [];
    const mat = []; // block id per face for texture lookup
  
    let indexCount = 0;
  
    // helper para push face (quad)
    function pushFace(x,y,z, w,h, nx,ny,nz, uoff, voff, blockId, axis){
      // postions - we create a quad on plane based on normal
      // compute base corner
      // We will create vertices in consistent winding
      // For simplicity, compute two axis vectors
      let ax,ay,az,bx,by,bz;
      if(nx!==0){ ax=0;ay=0;az=1; bx=0;by=1;bz=0; } // face on x-axis (normal +/-x)
      else if(ny!==0){ ax=1;ay=0;az=0; bx=0;by=0;bz=1; } // face on y
      else { ax=1;ay=0;az=0; bx=0;by=1;bz=0; } // z
  
      // base point = x,y,z
      const base = [x,y,z];
  
      // four corners
      const c0 = [base[0], base[1], base[2]];
      const c1 = [base[0]+w*ax, base[1]+w*ay, base[2]+w*az];
      const c2 = [base[0]+w*ax+ h*bx, base[1]+w*ay+ h*by, base[2]+w*az+ h*bz];
      const c3 = [base[0]+ h*bx, base[1]+ h*by, base[2]+ h*bz];
  
      // if normal positive, shift face outward  (thin epsilon)
      const eps = 0.001;
      c0[0]+=nx*eps; c0[1]+=ny*eps; c0[2]+=nz*eps;
      c1[0]+=nx*eps; c1[1]+=ny*eps; c1[2]+=nz*eps;
      c2[0]+=nx*eps; c2[1]+=ny*eps; c2[2]+=nz*eps;
      c3[0]+=nx*eps; c3[1]+=ny*eps; c3[2]+=nz*eps;
  
      vertices.push(...c0,...c1,...c2,...c3);
      for(let i=0;i<4;i++) normals.push(nx,ny,nz);
  
      // uv based on uoff,voff with simple scaling
      const tile = 1/8; // atlas grid
      const u0 = uoff*tile, v0 = voff*tile;
      const u1 = u0 + tile*w, v1 = v0 + tile*h;
      uvs.push(u0,v0, u1,v0, u1,v1, u0,v1);
  
      // indices (two triangles)
      indices.push(indexCount, indexCount+1, indexCount+2, indexCount, indexCount+2, indexCount+3);
      // material per face (store one per quad)
      mat.push(blockId);
      indexCount += 4;
    }
  
    // We'll perform greedy on each axis. For brevity e simplicidade, so we mesh faces for +X, -X, +Y, -Y, +Z, -Z via greedy on each 2D slice.
    // This is a simplified greedy: for each slice, create a mask of exposed faces and merge rectangles.
  
    // function to process a direction: dir = {dx,dy,dz}, normal, and plane dims w,h and iterate over slice axis
    function processDir(dir){
      const {dx,dy,dz, nx,ny,nz, uaxis, vaxis, sliceRange, wsize, hsize} = dir;
      for(let slice of sliceRange){
        // mask w x h
        const mask = new Array(wsize * hsize).fill(0);
        const matIds = new Array(wsize * hsize).fill(0);
  
        for(let v=0; v<hsize; v++){
          for(let u=0; u<wsize; u++){
            // compute 3d coords
            let x,y,z;
            if(dx!==0){
              x = slice;
              y = v;
              z = u;
            } else if(dy!==0){
              x = u;
              y = slice;
              z = v;
            } else {
              x = u;
              y = v;
              z = slice;
            }
            const bx = get(x, y, z);
            const nxB = get(x+dx, y+dy, z+dz);
            const exposed = (bx !== BLOCK.AIR) && (nxB === BLOCK.AIR || (nxB === BLOCK.WATER && bx !== BLOCK.WATER) || ( (bx===BLOCK.LEAVES) && nxB!==BLOCK.LEAVES ));
            if(exposed){
              mask[v*wsize + u] = 1;
              matIds[v*wsize + u] = bx;
            } else mask[v*wsize + u] = 0;
          }
        }
  
        // greedy merge on mask
        for(let v=0; v<hsize; v++){
          for(let u=0; u<wsize; u++){
            const i = v*wsize + u;
            if(mask[i]){
              // find width
              let w=1;
              while(u+w < wsize && mask[v*wsize + (u+w)] && matIds[v*wsize + (u+w)]===matIds[i]) w++;
              // find height
              let h=1;
              outer: while(v+h < hsize){
                for(let k=0;k<w;k++) if(!mask[(v+h)*wsize + (u+k)] || matIds[(v+h)*wsize + (u+k)]!==matIds[i]) break outer;
                h++;
              }
              // mark used
              for(let hh=0; hh<h; hh++) for(let ww=0; ww<w; ww++) mask[(v+hh)*wsize + (u+ww)] = 0;
  
              // compute world pos for quad
              let wx,wy,wz;
              if(dx!==0){
                wx = chunk.cx*CHUNK_SIZE + slice + (dx>0 ? 1 : 0);
                wy = v;
                wz = u;
                // width in y, height in z
                const wdim = w; const hdim = h;
                // push face at (wx - normal, wy, wz)
                pushFace(wx * 1 - nx*1, wy, wz, 1,1, nx,ny,nz, 0,0, matIds[i]);
              } else if(dy!==0){
                wx = chunk.cx*CHUNK_SIZE + u;
                wy = slice + (dy>0 ? 1 : 0);
                wz = v;
                pushFace(wx, wy - ny*1, wz, 1,1, nx,ny,nz, 0,0, matIds[i]);
              } else {
                wx = chunk.cx*CHUNK_SIZE + u;
                wy = v;
                wz = chunk.cz*CHUNK_SIZE + slice + (dz>0 ? 1 : 0);
                pushFace(wx, wy, wz - nz*1, 1,1, nx,ny,nz, 0,0, matIds[i]);
              }
              // Note: aqui pushFace usado com w,h=1 por simplicidade no UV. Pra um greedy completo deveriamos ajustar tamanhos e UVs.
            }
          }
        }
  
      }
    }
  
    // definicoes de direcoes
    const dirs = [
      {dx:1,dy:0,dz:0,nx:1,ny:0,nz:0, sliceRange: [...Array(CHUNK_SIZE).keys()], wsize:CHUNK_SIZE, hsize:WORLD_HEIGHT},
      {dx:-1,dy:0,dz:0,nx:-1,ny:0,nz:0, sliceRange: [...Array(CHUNK_SIZE).keys()].map(i=>i), wsize:CHUNK_SIZE, hsize:WORLD_HEIGHT},
      {dx:0,dy:1,dz:0,nx:0,ny:1,nz:0, sliceRange: [...Array(WORLD_HEIGHT).keys()], wsize:CHUNK_SIZE, hsize:CHUNK_SIZE},
      {dx:0,dy:-1,dz:0,nx:0,ny:-1,nz:0, sliceRange: [...Array(WORLD_HEIGHT).keys()], wsize:CHUNK_SIZE, hsize:CHUNK_SIZE},
      {dx:0,dy:0,dz:1,nx:0,ny:0,nz:1, sliceRange: [...Array(CHUNK_SIZE).keys()], wsize:CHUNK_SIZE, hsize:WORLD_HEIGHT},
      {dx:0,dy:0,dz:-1,nx:0,ny:0,nz:-1, sliceRange: [...Array(CHUNK_SIZE).keys()], wsize:CHUNK_SIZE, hsize:WORLD_HEIGHT}
    ];
  
    for(let d of dirs) processDir(d);
  
    return {positions: new Float32Array(vertices), normals: new Float32Array(normals), uvs: new Float32Array(uvs), indices: new Uint32Array(indices), mat};
  }
  
  /* ================= WebGL renderer ================= */
  class Renderer {
    constructor(canvas, world){
      this.canvas = canvas;
      this.gl = canvas.getContext("webgl2", {antialias:false}) || canvas.getContext("webgl", {antialias:false});
      if(!this.gl) alert("WebGL nao disponivel no navegador");
      this.world = world;
      this.init();
      window.addEventListener("resize", ()=>this.resize());
      this.resize();
    }
  
    init(){
      const gl = this.gl;
      // shaders simples
      const vs = `#version 300 es
      precision highp float;
      in vec3 aPos;
      in vec3 aNormal;
      in vec2 aUV;
      uniform mat4 uProj;
      uniform mat4 uView;
      out vec3 vNormal;
      out vec3 vPos;
      out vec2 vUV;
      void main(){
        vNormal = aNormal;
        vPos = aPos;
        vUV = aUV;
        gl_Position = uProj * uView * vec4(aPos,1.0);
      }`;
      const fs = `#version 300 es
      precision highp float;
      in vec3 vNormal;
      in vec3 vPos;
      in vec2 vUV;
      out vec4 outColor;
      uniform sampler2D uAtlas;
      uniform vec3 uLightDir;
      uniform float uTime;
      void main(){
        float nd = max(dot(normalize(vNormal), normalize(uLightDir)), 0.0);
        vec4 tex = texture(uAtlas, vUV);
        // ambient occlusion approximado: quanto mais alto, mais iluminado
        float ao = clamp((vPos.y / 64.0)*0.7 + 0.3, 0.0, 1.0);
        vec3 col = tex.rgb * (0.3 + nd*0.7) * ao;
        // agua tem leve transparencia
        if(tex.a < 0.5) discard;
        outColor = vec4(col, 1.0);
      }`;
      // compilar
      this.program = this.createProgram(vs,fs);
      this.attribs = {
        aPos: gl.getAttribLocation(this.program,"aPos"),
        aNormal: gl.getAttribLocation(this.program,"aNormal"),
        aUV: gl.getAttribLocation(this.program,"aUV")
      };
      this.uniforms = {
        uProj: gl.getUniformLocation(this.program,"uProj"),
        uView: gl.getUniformLocation(this.program,"uView"),
        uAtlas: gl.getUniformLocation(this.program,"uAtlas"),
        uLightDir: gl.getUniformLocation(this.program,"uLightDir"),
        uTime: gl.getUniformLocation(this.program,"uTime")
      };
  
      // buffers
      this.vbo = gl.createBuffer();
      this.nbo = gl.createBuffer();
      this.uvbo = gl.createBuffer();
      this.ibo = gl.createBuffer();
  
      // textura atlas gerada via canvas
      this.atlas = gl.createTexture();
      gl.bindTexture(gl.TEXTURE_2D, this.atlas);
      gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, gl.NEAREST);
      gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MAG_FILTER, gl.NEAREST);
      this.generateAtlas();
  
      // vao
      this.vao = gl.createVertexArray();
      gl.bindVertexArray(this.vao);
  
      gl.bindBuffer(gl.ARRAY_BUFFER, this.vbo);
      gl.enableVertexAttribArray(this.attribs.aPos);
      gl.vertexAttribPointer(this.attribs.aPos, 3, gl.FLOAT, false, 0, 0);
  
      gl.bindBuffer(gl.ARRAY_BUFFER, this.nbo);
      gl.enableVertexAttribArray(this.attribs.aNormal);
      gl.vertexAttribPointer(this.attribs.aNormal, 3, gl.FLOAT, false, 0, 0);
  
      gl.bindBuffer(gl.ARRAY_BUFFER, this.uvbo);
      gl.enableVertexAttribArray(this.attribs.aUV);
      gl.vertexAttribPointer(this.attribs.aUV, 2, gl.FLOAT, false, 0, 0);
  
      // settings
      gl.enable(gl.DEPTH_TEST);
      gl.enable(gl.CULL_FACE);
      gl.clearColor(0.53,0.81,0.92,1.0); // ceu
    }
  
    createProgram(vs,fs){
      const gl = this.gl;
      function compile(src,type){
        const s = gl.createShader(type);
        gl.shaderSource(s,src); gl.compileShader(s);
        if(!gl.getShaderParameter(s, gl.COMPILE_STATUS)){
          console.error(gl.getShaderInfoLog(s)); throw "shader error";
        }
        return s;
      }
      const v = compile(vs, gl.VERTEX_SHADER);
      const f = compile(fs, gl.FRAGMENT_SHADER);
      const p = gl.createProgram();
      gl.attachShader(p,v); gl.attachShader(p,f);
      gl.linkProgram(p);
      if(!gl.getProgramParameter(p, gl.LINK_STATUS)){ console.error(gl.getProgramInfoLog(p)); throw "link error"; }
      return p;
    }
  
    generateAtlas(){
      // cria atlas 8x8 tiles no canvas
      const tile = 64;
      const cols = 8, rows = 8;
      const cvs = document.createElement("canvas"); cvs.width = tile*cols; cvs.height = tile*rows;
      const ctx = cvs.getContext("2d");
      // gera varias texturas simples: cor + ruido
      function drawTile(ix,iy, colorA, colorB){
        const x = ix*tile, y = iy*tile;
        // gradiente
        const g = ctx.createLinearGradient(x,y,x+tile,y+tile);
        g.addColorStop(0,colorA); g.addColorStop(1,colorB);
        ctx.fillStyle = g; ctx.fillRect(x,y,tile,tile);
        // ruido
        const img = ctx.getImageData(x,y,tile,tile);
        for(let i=0;i<img.data.length;i+=4){
          const n = (Math.random()*40)|0;
          img.data[i] = Math.min(255, img.data[i] + n);
          img.data[i+1] = Math.min(255, img.data[i+1] + n);
          img.data[i+2] = Math.min(255, img.data[i+2] + n);
          img.data[i+3] = 255;
        }
        ctx.putImageData(img, x, y);
      }
      // preencher algumas tiles padrao
      drawTile(0,0, "#3b7d3b","#2e5b2e"); // grama
      drawTile(1,0, "#7a5230","#5a3b24"); // terra
      drawTile(2,0, "#7d7d7d","#5a5a5a"); // pedra
      drawTile(3,0, "#8b5a2b","#6d4624"); // madeira
      drawTile(4,0, "#2e8b2e","#1f651f"); // folha
      drawTile(5,0, "#3a76d1","#1c4ea0"); // agua
      // rest fill
      for(let y=1;y<rows;y++) for(let x=0;x<cols;x++){
        drawTile(x,y, `hsl(${(x*40+y*10)%360} 50% 50%)`,`hsl(${(x*40+y*10+20)%360} 30% 30%)`);
      }
  
      // upload para gl
      const gl = this.gl;
      gl.bindTexture(gl.TEXTURE_2D, this.atlas);
      gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA, gl.RGBA, gl.UNSIGNED_BYTE, cvs);
    }
  
    resize(){
      const dpr = window.devicePixelRatio || 1;
      const w = Math.floor(this.canvas.clientWidth * dpr);
      const h = Math.floor(this.canvas.clientHeight * dpr);
      if(this.canvas.width !== w || this.canvas.height !== h){
        this.canvas.width = w; this.canvas.height = h;
        this.gl.viewport(0,0,w,h);
      }
      this.aspect = w/h;
    }
  
    // preparar meshs proximos ao jogador
    updateMeshesAround(px, pz){
      const pcx = Math.floor(px / CHUNK_SIZE);
      const pcz = Math.floor(pz / CHUNK_SIZE);
      for(let dx=-RENDER_DISTANCE; dx<=RENDER_DISTANCE; dx++){
        for(let dz=-RENDER_DISTANCE; dz<=RENDER_DISTANCE; dz++){
          const cx = pcx + dx, cz = pcz + dz;
          const chunk = this.world.ensureChunk(cx,cz);
          if(chunk.needsRemesh){
            chunk.mesh = meshChunkGreedy(chunk, this.world);
            chunk.needsRemesh = false;
          }
        }
      }
    }
  
    draw(camera){
      const gl = this.gl;
      gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);
  
      // set program
      gl.useProgram(this.program);
  
      // proj matrix
      const proj = mat4_perspective(60 * Math.PI/180, this.aspect, 0.1, 1000.0);
      const view = camera.getViewMatrix();
  
      gl.uniformMatrix4fv(this.uniforms.uProj, false, proj);
      gl.uniformMatrix4fv(this.uniforms.uView, false, view);
      gl.uniform3fv(this.uniforms.uLightDir, [0.5, 0.8, 0.3]);
      gl.uniform1f(this.uniforms.uTime, performance.now()*0.001);
  
      // bind atlas
      gl.activeTexture(gl.TEXTURE0); gl.bindTexture(gl.TEXTURE_2D, this.atlas);
      gl.uniform1i(this.uniforms.uAtlas, 0);
  
      // draw each chunk within range
      const pcx = Math.floor(camera.pos.x / CHUNK_SIZE);
      const pcz = Math.floor(camera.pos.z / CHUNK_SIZE);
      for(let dx=-RENDER_DISTANCE; dx<=RENDER_DISTANCE; dx++){
        for(let dz=-RENDER_DISTANCE; dz<=RENDER_DISTANCE; dz++){
          const cx = pcx + dx, cz = pcz + dz;
          const key = `${cx},${cz}`;
          if(!this.world.chunks.has(key)) continue;
          const chunk = this.world.chunks.get(key);
          if(!chunk.mesh) continue;
          // simple frustum culling by distance
          const centerx = (cx+0.5)*CHUNK_SIZE, centerz = (cz+0.5)*CHUNK_SIZE;
          const dist = Math.hypot(centerx - camera.pos.x, centerz - camera.pos.z);
          if(dist > (RENDER_DISTANCE+0.5)*CHUNK_SIZE) continue;
  
          // upload buffers
          gl.bindBuffer(gl.ARRAY_BUFFER, this.vbo); gl.bufferData(gl.ARRAY_BUFFER, chunk.mesh.positions, gl.STATIC_DRAW);
          gl.bindBuffer(gl.ARRAY_BUFFER, this.nbo); gl.bufferData(gl.ARRAY_BUFFER, chunk.mesh.normals, gl.STATIC_DRAW);
          gl.bindBuffer(gl.ARRAY_BUFFER, this.uvbo); gl.bufferData(gl.ARRAY_BUFFER, chunk.mesh.uvs, gl.STATIC_DRAW);
          gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, this.ibo); gl.bufferData(gl.ELEMENT_ARRAY_BUFFER, chunk.mesh.indices, gl.STATIC_DRAW);
  
          // draw
          gl.bindVertexArray(this.vao);
          gl.drawElements(gl.TRIANGLES, chunk.mesh.indices.length, gl.UNSIGNED_INT, 0);
        }
      }
    }
  }
  
  /* ========= util math: simple mat4 perspective and lookAt ========= */
  function mat4_perspective(fovy, aspect, near, far){
    const f = 1.0/Math.tan(fovy/2);
    const nf = 1/(near - far);
    const out = new Float32Array(16);
    out[0]=f/aspect; out[1]=0; out[2]=0; out[3]=0;
    out[4]=0; out[5]=f; out[6]=0; out[7]=0;
    out[8]=0; out[9]=0; out[10]=(far+near)*nf; out[11]=-1;
    out[12]=0; out[13]=0; out[14]=(2*far*near)*nf; out[15]=0;
    return out;
  }
  function mat4_lookAt(eye, center, up){
    const z0 = eye[0]-center[0], z1 = eye[1]-center[1], z2 = eye[2]-center[2];
    let len = Math.hypot(z0,z1,z2); if(len===0) { z2=1; len=1; }
    const zx=z0/len, zy=z1/len, zz=z2/len;
    const xx = up[1]*zz - up[2]*zy;
    const xy = up[2]*zx - up[0]*zz;
    const xz = up[0]*zy - up[1]*zx;
    len = Math.hypot(xx,xy,xz); if(len===0) { xx=0; xy=0; xz=0; } else { xx/=len; xy/=len; xz/=len; }
    const yx = zy*xz - zz*xy;
    const yy = zz*xx - zx*xz;
    const yz = zx*xy - zy*xx;
    const out = new Float32Array(16);
    out[0]=xx; out[1]=yx; out[2]=zx; out[3]=0;
    out[4]=xy; out[5]=yy; out[6]=zy; out[7]=0;
    out[8]=xz; out[9]=yz; out[10]=zz; out[11]=0;
    out[12]= -(xx*eye[0] + xy*eye[1] + xz*eye[2]);
    out[13]= -(yx*eye[0] + yy*eye[1] + yz*eye[2]);
    out[14]= -(zx*eye[0] + zy*eye[1] + zz*eye[2]);
    out[15]=1;
    return out;
  }
  
  /* ================= jogador e controles ================= */
  class Player {
    constructor(world){
      this.world = world;
      this.pos = {x: 32, y: 20, z: 32}; // inicial
      this.vel = {x:0,y:0,z:0};
      this.yaw = 0; this.pitch = 0;
      this.height = 1.8;
      this.speed = 6;
      this.grounded = false;
    }
  
    getViewMatrix(){
      const eye = [this.pos.x, this.pos.y + this.height*0.1, this.pos.z];
      const dir = [
        Math.cos(this.pitch) * Math.sin(this.yaw),
        Math.sin(this.pitch),
        Math.cos(this.pitch) * Math.cos(this.yaw)
      ];
      const center = [eye[0]+dir[0], eye[1]+dir[1], eye[2]+dir[2]];
      return mat4_lookAt(eye, center, [0,1,0]);
    }
  
    // AABB colisao simples: testa se caixa do jogador colide com bloco solido
    collidesAt(nx, ny, nz){
      const minX = nx - 0.25, maxX = nx + 0.25;
      const minY = ny, maxY = ny + this.height;
      const minZ = nz - 0.25, maxZ = nz + 0.25;
      for(let x=Math.floor(minX); x<=Math.floor(maxX); x++){
        for(let y=Math.floor(minY); y<=Math.floor(maxY); y++){
          for(let z=Math.floor(minZ); z<=Math.floor(maxZ); z++){
            const b = this.world.getBlock(x,y,z);
            if(b !== BLOCK.AIR && b !== BLOCK.WATER && b !== BLOCK.LEAVES) return true;
          }
        }
      }
      return false;
    }
  
    update(dt, input){
      // gravity
      this.vel.y += GRAVITY * dt;
      const forward = {x: Math.sin(this.yaw), z: Math.cos(this.yaw)};
      const right = {x: Math.sin(this.yaw+Math.PI/2), z: Math.cos(this.yaw+Math.PI/2)};
      let movx=0, movz=0;
      if(input.keys['KeyW']) { movx += forward.x; movz += forward.z; }
      if(input.keys['KeyS']) { movx -= forward.x; movz -= forward.z; }
      if(input.keys['KeyA']) { movx += right.x; movz += right.z; }
      if(input.keys['KeyD']) { movx -= right.x; movz -= right.z; }
      const len = Math.hypot(movx, movz);
      if(len > 0.001) { movx /= len; movz /= len; }
      const desiredVx = movx * this.speed;
      const desiredVz = movz * this.speed;
      // simple smoothing
      this.vel.x = desiredVx;
      this.vel.z = desiredVz;
  
      // apply velocity stepwise with collision
      let nx = this.pos.x + this.vel.x * dt;
      if(!this.collidesAt(nx, this.pos.y, this.pos.z)) this.pos.x = nx; else this.vel.x = 0;
      let nz = this.pos.z + this.vel.z * dt;
      if(!this.collidesAt(this.pos.x, this.pos.y, nz)) this.pos.z = nz; else this.vel.z = 0;
      let ny = this.pos.y + this.vel.y * dt;
      if(!this.collidesAt(this.pos.x, ny, this.pos.z)){
        this.pos.y = ny; this.grounded = false;
      } else {
        // hit ground or ceiling
        if(this.vel.y < 0) this.grounded = true;
        this.vel.y = 0;
      }
  
      // jump
      if(input.keys['Space'] && this.grounded){
        this.vel.y = 9.0;
        this.grounded = false;
      }
  
      // keep above floor
      if(this.pos.y < 0.1) this.pos.y = 0.1;
    }
  }
  
  /* ================= input handler ================= */
  class Input {
    constructor(canvas){
      this.canvas = canvas;
      this.keys = {};
      this.mouseLocked = false;
      this.deltaX = 0; this.deltaY = 0;
      this.init();
    }
    init(){
      window.addEventListener("keydown", e=>{ this.keys[e.code]=true; });
      window.addEventListener("keyup", e=>{ this.keys[e.code]=false; });
      // pointer lock
      this.canvas.addEventListener("click", ()=> this.canvas.requestPointerLock());
      document.addEventListener("pointerlockchange", ()=> {
        this.mouseLocked = document.pointerLockElement === this.canvas;
      });
      document.addEventListener("mousemove", (e)=>{
        if(this.mouseLocked){ this.deltaX += e.movementX; this.deltaY += e.movementY; }
      });
      // mouse buttons
      this.mouseDown = [false,false,false];
      window.addEventListener("mousedown",(e)=>{ this.mouseDown[e.button]=true; });
      window.addEventListener("mouseup",(e)=>{ this.mouseDown[e.button]=false; });
      // touch optional: simple tap
      this.canvas.addEventListener("touchstart",(e)=>{ e.preventDefault(); this.mouseDown[0]=true; });
      this.canvas.addEventListener("touchend",(e)=>{ e.preventDefault(); this.mouseDown[0]=false; });
      // quickbar keys
      window.addEventListener("keydown",(e)=>{
        if(e.code.startsWith("Digit")) {
          const n = Number(e.key);
          if(n>=1 && n<=9){
            document.querySelectorAll(".slot").forEach(s=>s.classList.remove("selected"));
            const sel = document.querySelector(`.slot[data-slot='${n}']`);
            if(sel) sel.classList.add("selected");
            e.preventDefault();
          }
        }
      });
    }
  }
  
  /* ========= raycast para interacao com blocos ========= */
  function raycast(world, origin, dir, maxDist=8){
    // DDA voxel traversal
    let x = Math.floor(origin.x), y = Math.floor(origin.y), z = Math.floor(origin.z);
    let stepX = dir.x>0?1:-1, stepY = dir.y>0?1:-1, stepZ = dir.z>0?1:-1;
    let tMaxX = ((x + (stepX>0?1:0)) - origin.x) / dir.x;
    let tMaxY = ((y + (stepY>0?1:0)) - origin.y) / dir.y;
    let tMaxZ = ((z + (stepZ>0?1:0)) - origin.z / dir.z); // careful fallback
    if(!isFinite(tMaxX)) tMaxX = Infinity;
    if(!isFinite(tMaxY)) tMaxY = Infinity;
    if(!isFinite(tMaxZ)) tMaxZ = Infinity;
    const tDeltaX = Math.abs(1 / dir.x || Infinity);
    const tDeltaY = Math.abs(1 / dir.y || Infinity);
    const tDeltaZ = Math.abs(1 / dir.z || Infinity);
  
    let dist = 0;
    while(dist <= maxDist){
      const b = world.getBlock(x,y,z);
      if(b !== BLOCK.AIR && b !== BLOCK.WATER && b !== BLOCK.LEAVES) {
        return {hit:true, bx:x, by:y, bz:z};
      }
      if(tMaxX < tMaxY){
        if(tMaxX < tMaxZ){ x += stepX; dist = tMaxX; tMaxX += tDeltaX; }
        else { z += stepZ; dist = tMaxZ; tMaxZ += tDeltaZ; }
      } else {
        if(tMaxY < tMaxZ){ y += stepY; dist = tMaxY; tMaxY += tDeltaY; }
        else { z += stepZ; dist = tMaxZ; tMaxZ += tDeltaZ; }
      }
      if(!isFinite(dist)) break;
    }
    return {hit:false};
  }
  
  /* ================= aplicativo principal ================= */
  window.addEventListener("load", ()=>{
    const canvas = document.getElementById("glcanvas");
    const world = new World(12345);
    const renderer = new Renderer(canvas, world);
    const input = new Input(canvas);
    const player = new Player(world);
  
    // quick UI bindings
    const coordsEl = document.getElementById("coords");
    const infoEl = document.getElementById("info");
    const hotbarEls = document.querySelectorAll(".slot");
    let selectedBlock = BLOCK.GRASS;
    hotbarEls.forEach((el)=>{
      el.addEventListener("click", ()=>{
        hotbarEls.forEach(s=>s.classList.remove("selected"));
        el.classList.add("selected");
        selectedBlock = ({1:BLOCK.GRASS,2:BLOCK.DIRT,3:BLOCK.STONE,4:BLOCK.WOOD,5:BLOCK.LEAVES,6:BLOCK.WATER}[Number(el.dataset.slot)] || BLOCK.AIR);
      });
    });
  
    // load player pos saved in storage if any
    try {
      const raw = localStorage.getItem("minicraft_world");
      if(raw){
        const data = JSON.parse(raw);
        if(data.player){ player.pos.x = data.player.px; player.pos.y = data.player.py; player.pos.z = data.player.pz; }
      }
    } catch(e){}
  
    // main loop
    let last = performance.now();
    let fpsTime = 0, frames = 0;
    function frame(){
      const now = performance.now();
      const dt = Math.min(0.05, (now - last)/1000);
      last = now;
  
      // mouse look
      if(input.mouseLocked){
        player.yaw -= input.deltaX * 0.002;
        player.pitch -= input.deltaY * 0.002;
        input.deltaX = 0; input.deltaY = 0;
        if(player.pitch > 1.4) player.pitch = 1.4;
        if(player.pitch < -1.4) player.pitch = -1.4;
      }
  
      // update
      player.update(dt, input);
  
      // update meshes near player center
      renderer.updateMeshesAround(player.pos.x, player.pos.z);
  
      // draw
      renderer.draw(player);
  
      // hits with mouse buttons
      if(input.mouseDown[0] || input.mouseDown[2]){
        // compute ray dir from camera
        const dir = {
          x: Math.cos(player.pitch) * Math.sin(player.yaw),
          y: Math.sin(player.pitch),
          z: Math.cos(player.pitch) * Math.cos(player.yaw)
        };
        const origin = {x: player.pos.x, y: player.pos.y + 0.9, z: player.pos.z};
        const hit = raycast(world, origin, dir, 6);
        if(hit.hit){
          if(input.mouseDown[0]){ // left -> remove
            world.setBlock(hit.bx, hit.by, hit.bz, BLOCK.AIR);
          } else if(input.mouseDown[2]){ // right -> place at adjacent (approx: along -dir small)
            const px = Math.floor(hit.bx - Math.sign(dir.x)*0.001);
            // choose adjacent side: put block next to face - we approximate using rounding
            const placeX = hit.bx + Math.sign(dir.x);
            const placeY = hit.by + Math.sign(dir.y);
            const placeZ = hit.bz + Math.sign(dir.z);
            // better: place at last empty position along ray before hit
            // simple fallback: try hit.bx +1 on x, else above
            let placed = false;
            const tryPos = [[hit.bx+1,hit.by,hit.bz],[hit.bx-1,hit.by,hit.bz],[hit.bx,hit.by+1,hit.bz],[hit.bx,hit.by,hit.bz+1],[hit.bx,hit.by,hit.bz-1]];
            for(let p of tryPos){
              if(world.getBlock(p[0],p[1],p[2])===BLOCK.AIR){
                world.setBlock(p[0],p[1],p[2], selectedBlock);
                placed = true; break;
              }
            }
            if(!placed){
              // última alternativa, acima
              if(world.getBlock(hit.bx, hit.by+1, hit.bz)===BLOCK.AIR) world.setBlock(hit.bx, hit.by+1, hit.bz, selectedBlock);
            }
          }
          input.mouseDown[0] = input.mouseDown[2] = false;
        }
      }
  
      // UI updates
      coordsEl.textContent = `x:${player.pos.x.toFixed(1)} y:${player.pos.y.toFixed(1)} z:${player.pos.z.toFixed(1)}`;
      frames++; fpsTime += dt;
      if(fpsTime > 0.5){
        infoEl.textContent = `FPS: ${(frames / fpsTime).toFixed(0)}`;
        fpsTime = 0; frames = 0;
      }
  
      requestAnimationFrame(frame);
    }
    requestAnimationFrame(frame);
  
    // keyboard shortcuts: save/load
    window.addEventListener("keydown", (e)=>{
      if(e.code === "KeyP") {
        world.saveState(player);
        e.preventDefault();
      }
      if(e.code === "KeyL") {
        world.loadFromStorage();
        alert("Mundo recarregado (chunks modificados restaurados).");
      }
    });
  
    // instrucoes rapidas na consola
    console.log("MiniCraft demo: P para salvar, L para recarregar. Clique no canvas para travar o mouse.");
  });
  