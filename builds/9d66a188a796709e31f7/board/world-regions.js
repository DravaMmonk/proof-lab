// Cut a single sheet into orthogonal regions. The packing pass reserves
// space for cards and routing. All the remaining space belongs to one of
// the two neighbors, up to the shared cut between them.
function band(tile,left,right,top,bottom){
  const prev=tile.strips.at(-1)
  if(prev&&prev.left===left&&prev.right===right)prev.bottom=bottom
  else tile.strips.push({left,right,top,bottom})
}

function contour(t){
  const a=[],b=[]
  for(const {left,right,top,bottom} of t.strips){
    for(const [edge,x] of [[a,left],[b,right]]){
      if(edge.at(-1)?.[0]===x)edge.pop()
      else edge.push([x,top])
      edge.push([x,bottom])
    }
  }
  t.border=a.concat(b.reverse())
  t.extent={left:Math.min(...a.map(p=>p[0])),right:Math.max(...b.map(p=>p[0])),
    top:t.strips[0].top,bottom:t.strips.at(-1).bottom}
}

// Sample equal angular steps so the stair treads also stay short at the
// poles. Round outward to keep every reserved circuit inside the sheet.
export function oval(rx,ry){
  const sheet={strips:[]},steps=48
  let y=0
  for(let i=1;i<=steps;i++){
    const angle=i*Math.PI/(2*steps)
    const x=Math.ceil(rx*Math.sin(angle))
    const end=ry-Math.floor(ry*Math.cos(angle))
    band(sheet,rx-x,rx+x,y,end)
    y=end
  }
  for(const b of sheet.strips.slice().reverse())band(sheet,b.left,b.right,2*ry-b.bottom,2*ry-b.top)
  contour(sheet)
  return sheet
}

// Merge collinear segments before stroking. A seam must not get darker
// or restart its dash pattern where two outlines meet at a T junction.
function seams(tiles,local){
  const axes=[new Map(),new Map()]
  for(const {border,index} of tiles)for(const [i,p] of border.entries()){
    const q=border.at(i-1),axis=p[0]===q[0]?0:1
    const lines=axes[axis],fixed=p[axis]
    if(!lines.has(fixed))lines.set(fixed,local?new Map():[])
    const line=lines.get(fixed)
    const a=p[1-axis],b=q[1-axis]
    if(local){
      if(!line.has(index))line.set(index,[])
      line.get(index).push(a,b)
    }else line.push([Math.min(a,b),Math.max(a,b)])
  }
  const paths=[]
  for(const [i,lines] of axes.entries())for(const [fixed,line] of lines){
    const pairs=local?[]:line
    // Local hit areas stay separate. Pairing a level's sorted endpoints
    // removes the shared stretch, even when one task is wider than the next.
    if(local)for(const ends of line.values()){
      ends.sort((a,b)=>a-b)
      for(let j=0;j<ends.length;j+=2)if(ends[j]<ends[j+1])pairs.push([ends[j],ends[j+1]])
    }
    let last
    for(const [a,b] of pairs.sort((p,q)=>p[0]-q[0])){
      if(last&&a<=last[1-i])last[1-i]=Math.max(b,last[1-i])
      else{
        last=i?[b,fixed]:[fixed,b]
        paths.push([i?[a,fixed]:[fixed,a],last])
      }
    }
  }
  return paths
}

// Sweep only changes of ownership or circuit width. Contiguous bands with
// the same sides merge, so tasks never leave a transverse line in a level.
export function partition(tiles,sheet){
  const events=new Map()
  function event(y){
    if(!events.has(y))events.set(y,{start:[],end:[]})
    return events.get(y)
  }
  if(sheet)for(const strip of sheet.strips)event(strip.top).strip=strip
  for(const t of tiles){
    t.strips=[]
    let top=t.north
    for(const [i,p] of t.sections.entries()){
      const next=t.sections[i+1]
      const end=next?(p.bottom+next.top)/2:t.south
      const item={p,t}
      event(top).start.push(item)
      event(end).end.push(item)
      top=end
    }
  }
  const active=new Set()
  let top,strip
  for(const [bottom,change] of [...events].sort(([a],[b])=>a-b)){
    const row=[...active].sort((a,b)=>a.p.x-b.p.x)
    let left=strip?.left
    for(const [i,{t,p}] of row.entries()){
      const next=row[i+1]?.p
      const right=!next?strip?.right??p.right:
        t===tiles[0]&&!sheet?p.right:row[i+1].t===tiles[0]&&!sheet?next.left:
        (p.right+next.left)/2
      band(t,left??p.left,right,top,bottom)
      left=right
    }
    top=bottom
    if(change.strip)strip=change.strip
    for(const v of change.end)active.delete(v)
    for(const v of change.start)active.add(v)
  }
  for(const t of tiles)contour(t)
  return seams(tiles,!sheet)
}

export function covers(t,x,y,dx=0,dy=0){
  const box=t.extent
  return x+dx>=box.left&&x-dx<box.right&&y+dy>=box.top&&y-dy<box.bottom&&
    t.strips.some(b=>x+dx>=b.left&&x-dx<b.right&&y+dy>=b.top&&y-dy<b.bottom)
}
