import {icon} from '../assets/art.js'

const taskSymbols={
  construction:'M13 6.4 19 9.7v6.6l-6 3.3-6-3.3V9.7zM7 9.7l6 3.3 6-3.3M13 13v6.6',
  definition:'M18.3 13a5.3 5.3 0 1 1-10.6 0 5.3 5.3 0 1 1 10.6 0M15 13a2 2 0 1 1-4 0 2 2 0 1 1 4 0M13 6v1.7M13 18.3V20M6 13h1.7M18.3 13H20M8 8l1.25 1.25M16.75 16.75 18 18M8 18l1.25-1.25M16.75 9.25 18 8',
  proof:'M13 6.2Q16 8 19 8.5V12q0 5-6 8-6-3-6-8V8.5Q10 8 13 6.2ZM13 6.5v13'
}
export function taskSymbol(kind){
  return '<svg aria-hidden="true" width="26" height="26" viewBox="0 0 26 26" fill="none" stroke="currentColor" stroke-linecap="round" stroke-linejoin="round">'+
    '<circle cx="13" cy="13" r="11.75" pathLength="80" stroke-width="1.6"/><path stroke-width="1.9" d="'+taskSymbols[kind]+'"/></svg>'
}

export function taskMark(task,status,attrs=''){
  const badge=status==='ready'?'':icon(status==='done'?'check':'lock',13)
  return '<span class="task-mark '+status+'"'+attrs+'>'+taskSymbol(task.taskKind)+badge+'</span>'
}
