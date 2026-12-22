import {workspace} from './workspace.js'
import {session} from '../course/session.js'
import {separateCards} from './flow.js'
import {boardCards,cardBox,position} from './layout.js'
import {draftGate,draw} from './render.js'

// Measure once per gesture. Only the detached layout boxes follow the pointer.
export function beginPreview(id,kind){
  const cards=boardCards()
  for(const c of cards)[c.x,c.y]=position(c.id)
  if(!id){
    id='p'+session.board.uid
    const gate=draftGate(kind,id)
    cards.push(cardBox(gate,id,0,0))
    gate.style.transform='translate(-50%,-50%) scale('+workspace.camera.z+')'
  }
  const moving=cards.find(c=>c.id===id)
  function show(point,cursor){
    let layout
    if(point){
      moving.x=Math.round(point[0])
      moving.y=Math.round(point[1])
      layout=separateCards(cards,id,session.board.links)
    }
    if(cursor){
      const dest=layout?.get(id)
      const [x,y]=dest?dest.map((v,i)=>cursor[i]+(v-point[i])*workspace.camera.z):cursor
      moving.el.style.left=x+'px'
      moving.el.style.top=y+'px'
    }
    for(const card of cards){
      if(card===moving)continue
      const [x,y]=layout?.get(card.id)??[card.x,card.y]
      card.el.style.left=x+'px'
      card.el.style.top=y+'px'
    }
    draw()
  }
  return show
}
