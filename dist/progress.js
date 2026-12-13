import {validate,infer} from './proof.js'

export const actions=[
  ['unlockChapter','解锁本章所有关卡'],
  ['finishChapter','通关本章'],
  ['unlockSeries','解锁本系列'],
  ['finishSeries','通关本系列'],
  ['unlockAll','解锁全部']
]

export function targets(lessons,current,choice){
  if(!actions.some(([key])=>key===choice))throw Error('请选择操作。')
  const series=l=>l.config.series?.id??1
  return lessons.filter(l=>choice==='unlockAll'||(series(l)===series(current)&&
    (!choice.endsWith('Chapter')||l.chapterIndex===current.chapterIndex)))
}

export function applyProgress(state,lessons,current,choice){
  if(!state.developer)throw Error('开发者模式未开启。')
  const selected=targets(lessons,current,choice)
  if(choice.startsWith('finish')){
    // Validate the entire batch before writing a single save.
    for(const l of selected){
      const answer=l.config.referenceAnswer
      if(!validate(answer,l)||!l.cases.every(t=>infer(answer,t).pass))
        throw Error(l.number+' 的参考答案未通过验证，未更改进度。')
    }
    const done=new Set(state.done)
    for(const l of selected){
      const group=state.sets[l.id]??={saves:[],index:0}
      const answer=l.config.referenceAnswer
      const existing=group.saves.findIndex(s=>s.reference&&JSON.stringify(s.board)===JSON.stringify(answer))
      if(existing<0){
        let name='参考答案',index=2
        while(group.saves.some(s=>s.name===name))name='参考答案 '+index++
        group.index=group.saves.push({name,reference:true,board:structuredClone(answer)})-1
      }else group.index=existing
      done.add(lessons.indexOf(l))
    }
    state.done=[...done]
  }else if(choice==='unlockAll')state.open=true
  else state.grants=[...new Set([...state.grants,...selected.map(l=>l.id)])]
  return selected.length
}

// Each About window owns one gesture. Extra taps invalidate the current run.
export function aboutGesture(){
  let count=0,last=-Infinity
  return {
    tap(now){count=now-last<1500?count+1:1;last=now},
    interrupt(){count=0},
    close(now){return count===5&&now>=last&&now-last<=3000}
  }
}
