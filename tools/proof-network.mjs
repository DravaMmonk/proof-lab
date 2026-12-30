// Spatial edits have no effect on proof status. A changed input marks the live
// draft downstream for checking. It never awards a proof or modifies the journal.
export function network(rows){
  const cards=[],wires=[]
  for(const [task,,list] of rows){
    for(const [id,label,kind] of list){
      cards.push({i:cards.length,id,task,label,kind,inputs:[],uses:new Set(),dirty:false,x:0,y:0})
    }
  }
  let index=0
  for(const [,,list] of rows)for(const [,,,args,imports] of list){
    const to=cards[index++]
    for(const source of [...args,...imports]){
      const from=cards[source]
      const wire={i:wires.length,base:from,from,to,slot:to.inputs.length,imported:to.inputs.length>=args.length}
      from.uses.add(wire)
      to.inputs.push(wire)
      wires.push(wire)
    }
  }

  function downstream(start){
    const seen=new Set([start])
    for(const n of seen)for(const edge of n.uses)seen.add(edge.to)
    return seen
  }

  function connect(wire,from){
    if(wire.from===from)return new Set()
    const affected=downstream(wire.to)
    if(affected.has(from))return null
    wire.from?.uses.delete(wire)
    wire.from=from
    from?.uses.add(wire)

    // Recompute in dependency order, including both arms of a diamond.
    const pending=new Map(),ready=[]
    for(const n of affected){
      let count=0
      for(const e of n.inputs)if(affected.has(e.from))count++
      pending.set(n,count)
      if(!count)ready.push(n)
    }
    for(const n of ready){
      n.dirty=n.inputs.some(e=>e.from!==e.base||e.from.dirty)
      for(const {to} of n.uses){
        const remaining=pending.get(to)-1
        pending.set(to,remaining)
        if(!remaining)ready.push(to)
      }
    }
    return affected
  }
  return {cards,wires,downstream,connect}
}

// Pack each circuit along the signal axis. Neighboring circuits share a single
// coordinate system. Positions do not constrain hit testing or wiring.
export function place(cards,rows,layout,portrait){
  const blocks=[]
  let offset=0
  for(const [,,list] of rows){
    const items=cards.slice(offset,offset+list.length)
    offset+=items.length
    const ranks=new Map()
    function rank(n){
      if(ranks.has(n))return ranks.get(n)
      const value=Math.max(0,...n.inputs.filter(e=>!e.imported).map(e=>rank(e.base)+1))
      ranks.set(n,value)
      return value
    }
    const lanes=[]
    for(const n of items)(lanes[rank(n)]??=[]).push(n)
    const [x,y]=layout.rects[blocks.length]
    blocks.push({band:portrait?x:y,order:portrait?y:x,lanes})
  }
  blocks.sort((a,b)=>a.band-b.band||a.order-b.order)
  const dx=portrait?144:174,dy=portrait?98:74
  const length=portrait?layout.height:layout.width
  const skyline=Array(portrait?138:80).fill(0)
  for(const {order,lanes} of blocks){
    const desired=(order+.5)*skyline.length/length-lanes.length/2
    let best=Infinity,start=0,mid=0
    for(let i=0;i<=skyline.length-lanes.length;i++){
      let center=0
      for(let j=0;j<lanes.length;j++)center=Math.max(center,skyline[i+j]+lanes[j].length/2)
      const score=center+Math.abs(desired-i)*.11
      if(score<best){best=score;start=i;mid=center}
    }
    lanes.forEach((lane,j)=>{
      const pos=start+j
      lane.forEach((n,k)=>{
        const side=mid-lane.length/2+k
        n.x=(portrait?side:pos)*dx
        n.y=(portrait?pos:side)*dy
      })
      skyline[pos]=mid+lane.length/2
    })
  }
}

// A broad phase for ports and card centers. Callers measure only the hits.
export function spatialIndex(cards){
  const bins=new Map()
  const size=240
  const cell=v=>Math.floor(v/size)
  const key=(x,y)=>x+','+y
  function insert(n){
    const k=key(cell(n.x),cell(n.y))
    if(!bins.has(k))bins.set(k,new Set())
    bins.get(k).add(n)
  }
  for(const c of cards)insert(c)
  function move(n,x,y){
    const k=key(cell(n.x),cell(n.y)),bin=bins.get(k)
    bin.delete(n)
    if(!bin.size)bins.delete(k)
    n.x=x
    n.y=y
    insert(n)
  }
  function around(x,y,rx,ry=rx){
    const hits=[]
    for(let i=cell(x-rx);i<=cell(x+rx);i++)for(let j=cell(y-ry);j<=cell(y+ry);j++){
      const bin=bins.get(key(i,j))
      if(bin)for(const n of bin)if(Math.abs(n.x-x)<=rx&&Math.abs(n.y-y)<=ry)hits.push(n)
    }
    return hits
  }
  return {move,around}
}
