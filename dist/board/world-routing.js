// Visibility graph of the gutters. A ray stops at the first facing side,
// so an arbitrarily long dependency cannot cut through an unrelated board.
export function corridors(tiles,phone){
  const boxes=tiles.map(t=>({l:t.left-16,r:t.right+16,u:t.top-16,b:t.bottom+16}))
  // In a sparse local view, two diagonal neighbors may not share a row
  // or column. The outside gutter connects their otherwise disjoint rays.
  const frame={l:Math.min(...boxes.map(b=>b.l))-14,r:Math.max(...boxes.map(b=>b.r))+14,
    u:Math.min(...boxes.map(b=>b.u))-14,b:Math.max(...boxes.map(b=>b.b))+14,points:new Map()}
  const vertices=[]
  function point(box,x,y){
    const key=x+','+y
    if(box.points.has(key))return box.points.get(key)
    const v={x,y,index:vertices.length,links:[]}
    vertices.push(v)
    box.points.set(key,v)
    return v
  }
  function link(a,b){
    a.links.push(b);b.links.push(a)
  }
  for(const x of [frame.l,frame.r])for(const y of [frame.u,frame.b])point(frame,x,y)
  for(const b of boxes)b.points=new Map()
  for(const [i,b] of boxes.entries()){
    const {x,y}=tiles[i]
    b.entry=phone?point(b,x,b.u):point(b,b.l,y)
    b.exit=phone?point(b,x,b.b):point(b,b.r,y)
    for(const v of [b.u,y,b.b]){
      let left,right
      for(const o of boxes)if(o!==b&&o.u<=v&&o.b>=v){
        if(o.r<b.l&&(!left||o.r>left.r))left=o
        if(o.l>b.r&&(!right||o.l<right.l))right=o
      }
      const l=point(b,b.l,v),r=point(b,b.r,v)
      link(l,point(left||frame,left?.r??frame.l,v))
      link(r,point(right||frame,right?.l??frame.r,v))
    }
    for(const u of [b.l,x,b.r]){
      let top,bottom
      for(const o of boxes)if(o!==b&&o.l<=u&&o.r>=u){
        if(o.b<b.u&&(!top||o.b>top.b))top=o
        if(o.u>b.b&&(!bottom||o.u<bottom.u))bottom=o
      }
      link(point(b,u,b.u),point(top||frame,u,top?.b??frame.u))
      link(point(b,u,b.b),point(bottom||frame,u,bottom?.u??frame.b))
    }
  }
  const ports=new Map()
  for(const [i,b] of [...boxes,frame].entries()){
    const points=[...b.points.values()]
    function side(axis,value,cross){
      const list=points.filter(p=>p[axis]===value).sort((a,b)=>a[cross]-b[cross])
      for(let i=1;i<list.length;i++)link(list[i-1],list[i])
    }
    side('x',b.l,'y');side('x',b.r,'y')
    side('y',b.u,'x');side('y',b.b,'x')
    if(b!==frame)ports.set(tiles[i],{entry:b.entry,exit:b.exit})
  }
  const shortest=search(vertices.length)
  return (a,b)=>shortest(ports.get(a).exit,ports.get(b).entry)
}

// A* over the shared graph. Reuse scratch memory between connections and
// favor straight sections when several corridors have similar lengths.
function search(size){
  const costs=new Float64Array(size),via=new Array(size),seen=new Int32Array(size)
  let generation=0
  const heap=[]
  function enqueue(item){
    let j=heap.length
    while(j){
      const p=(j-1)>>1
      if(heap[p].score<=item.score)break
      heap[j]=heap[p]
      j=p
    }
    heap[j]=item
  }
  function take(){
    const first=heap[0],last=heap.pop()
    if(heap.length){
      let i=0
      while(i*2+1<heap.length){
        let c=i*2+1
        if(c+1<heap.length&&heap[c+1].score<heap[c].score)c++
        if(heap[c].score>=last.score)break
        heap[i]=heap[c]
        i=c
      }
      heap[i]=last
    }
    return first
  }
  const distance=(p,q)=>Math.abs(p.x-q.x)+Math.abs(p.y-q.y)
  return (start,end)=>{
    generation++
    heap.length=0
    function visit(v,previous,cost){
      const i=v.index
      if(seen[i]===generation&&cost>=costs[i])return
      costs[i]=cost;via[i]=previous;seen[i]=generation
      enqueue({v,cost,score:cost+distance(v,end)})
    }
    visit(start,null,0)
    while(heap.length){
      const {v,cost}=take()
      if(cost>costs[v.index])continue
      if(v===end){
        const result=[]
        for(let p=v;p;p=via[p.index])result.push([p.x,p.y])
        return result.reverse()
      }
      const prev=via[v.index]
      for(const other of v.links)if(other!==prev){
        const turn=prev&&other.x!==prev.x&&other.y!==prev.y
        visit(other,v,cost+distance(v,other)+(turn?28:0))
      }
    }
    throw Error('Disconnected map corridors')
  }
}

export function simplify(points){
  const line=[]
  for(const p of points){
    const a=line.at(-2),b=line.at(-1)
    if(b&&p[0]===b[0]&&p[1]===b[1])continue
    if(a&&(a[0]===b[0]&&b[0]===p[0]||a[1]===b[1]&&b[1]===p[1]))line.pop()
    line.push(p)
  }
  return line
}
