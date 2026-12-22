import assert from 'node:assert/strict'
import {execFileSync} from 'node:child_process'
import {mkdtempSync,mkdirSync,rmSync,writeFileSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {join} from 'node:path'
import {changelog} from './versions.mjs'

const root=mkdtempSync(join(tmpdir(),'proof-versions-'))
const local=join(root,'local'),remote=join(root,'remote.git')
const git=(...args)=>execFileSync('git',['-c','user.name=Test','-c','user.email=test@example.invalid',
  '-c','commit.gpgSign=false','-c','core.hooksPath=/dev/null',...args],
  {cwd:local,encoding:'utf8',stdio:'pipe'}).trim()
const write=(name,body)=>writeFileSync(join(local,name),body)
function commit(title){
  write('dist/game.js',title)
  git('add','.')
  git('commit','-qm',title)
}
try{
  mkdirSync(join(local,'dist'),{recursive:true})
  git('init','-q','-b','main')
  git('init','-q','--bare','-b','main',remote)
  git('remote','add','origin',remote)
  write('dist/index.html','<html data-version="0.1.0" data-release="0000">')
  commit('baseline')
  git('push','-q','origin','main')
  const initial={entries:[{version:'0.1.0',commit:git('rev-parse','HEAD'),date:'2026-12-15',changes:['首版']}]}
  let snapshot=initial
  function check(version,pending){
    snapshot=changelog(snapshot,local)
    assert.equal(snapshot.entries[0].version,version)
    assert.equal(!!snapshot.entries[0].pending,pending)
    assert.equal(new Set(snapshot.entries.map(e=>e.version)).size,snapshot.entries.length)
    assert.deepEqual(changelog(snapshot,local),snapshot)
  }
  check('0.1.0',false)
  write('dist/index.html','<html data-version="0.1.0" data-release="abc">')
  write('dist/release.json','{}')
  write('dist/changelog.json','{}')
  check('0.1.0',false)
  write('dist/game.js','first edit')
  check('0.1.1',true)
  const notes=['画布操作｜元件会自动让开。','验证反馈｜输入有误时显示红叉。']
  snapshot.entries[0].changes=notes
  commit('first')
  check('0.1.1',true)
  commit('second')
  check('0.1.2',true)
  git('push','-q','origin','main:gh-pages')
  check('0.1.2',true)
  git('remote','set-url','--push','origin',join(root,'missing.git'))
  assert.throws(()=>git('push','origin','main'))
  check('0.1.2',true)
  git('remote','set-url','--push','origin',remote)
  git('push','-q','origin','main')
  check('0.1.2',false)
  assert.deepEqual(snapshot.entries[0].changes,notes)
  git('push','-q','origin','main')
  check('0.1.2',false)
  write('dist/game.js','next change')
  check('0.1.3',true)
  commit('third')
  check('0.1.3',true)
  assert.deepEqual(snapshot.entries[0].changes,['正在整理本次更新内容。'])
  assert.deepEqual(snapshot.entries[1].changes,notes)
  git('push','-q','origin','main')
  check('0.1.3',false)
  commit('fourth')
  git('push','-q','origin','main')
  commit('fifth')
  git('push','-q','origin','main')
  check('0.1.5',false)
  assert.deepEqual(changelog(initial,local).entries.map(e=>e.version),['0.1.5','0.1.4','0.1.3','0.1.2','0.1.0'])
  git('reflog','expire','--expire=now','refs/remotes/origin/main')
  check('0.1.5',false)
  snapshot.entries[0].republish=true
  commit('same-version repair')
  check('0.1.5',false)
  git('push','-q','origin','main')
  check('0.1.5',false)
  assert.equal(snapshot.entries[0].commit,git('rev-parse','HEAD'))
  assert(!snapshot.entries[0].republish)
  write('dist/game.js','normal change')
  check('0.1.6',true)
  commit('new chapter')
  check('0.1.6',true)
  commit('complete chapter')
  check('0.1.7',true)
  snapshot.entries[0].minor=true
  check('0.2.1',true)
  delete snapshot.entries[0].minor
  check('0.1.7',true)
  snapshot.entries[0].minor=true
  snapshot.entries[0].changes=notes
  check('0.2.1',true)
  git('push','-q','origin','main')
  check('0.2.1',false)
  assert(!snapshot.entries[0].minor)
  assert.deepEqual(snapshot.entries[0].changes,notes)
  write('dist/game.js','small follow-up')
  check('0.2.2',true)
  assert(!snapshot.entries[0].minor)
  snapshot.entries[0].minor=true
  check('0.3.0',true)
  console.log('Version batches passed: edits, commits, push boundaries, retries and saved history.')
}finally{rmSync(root,{recursive:true,force:true})}
