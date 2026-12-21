import assert from 'node:assert/strict'
import {curve,wireRouter} from '../dist/board/wire-path.js'

// Sample the straight and rounded parts of an SVG detour in board coordinates.
function inspect({d,bounds},from,to,cards){
  assert(!/NaN|Infinity/.test(d+bounds))
  assert(d.startsWith('M'+from.join(' '))&&d.endsWith('L'+to.join(' ')))
  assert(d.includes(' Q'))
  const [left,top,w,h]=[...bounds.matchAll(/"([^"]+)"/g)].map(m=>+m[1])
  let [x,y]=from
  for(const match of d.matchAll(/([QL])([\d. e+-]+)/g)){
    const args=match[2].trim().split(' ').map(Number)
    const [u,v]=args.slice(-2)
    const [a,b]=match[1]==='Q'?args:[(x+u)/2,(y+v)/2]
    for(let i=0;i<=100;i++){
      const t=i/100,s=1-t
      const px=x*s*s+2*a*t*s+u*t*t,py=y*s*s+2*b*t*s+v*t*t
      assert(px>left&&px<left+w&&py>top&&py<top+h)
      for(const {from:[l,r],to:[m,n]} of cards)
        assert(px<l||px>m||py<r||py>n,d)
    }
    x=u;y=v
  }
}
for(const phone of [false,true]){
  const at=(x,y)=>phone?[x,y]:[y,x]
  const cards=[[35,65,85,112],[77,97,165,165],[-12,183,62,251]]
    .map(([x,y,u,v])=>({from:at(x,y),to:at(u,v)}))
  const route=wireRouter(cards,phone)
  const a=at(60,0),b=at(60,304)
  assert.deepEqual(route(at(240,0),at(200,300)),curve(at(240,0),at(200,300),phone))
  assert.deepEqual(wireRouter([],phone)(a,b),curve(a,b,phone))
  inspect(route(a,b),a,b,cards)
  inspect(route(b,a),b,a,cards)
  const parallel=wireRouter([{from:at(20,70),to:at(100,130)}],phone)
  assert.notEqual(parallel(a,b).d,parallel(a,b).d)
}
