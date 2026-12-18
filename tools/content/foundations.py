"""Generate the foundations series from seed levels and term trees."""
import json,re
from pathlib import Path
from bundle import save,read,publish
chapters=['','类型与项','函数与证明','命题逻辑','谓词与量词','等式与代换','经典逻辑','集合与关系','归纳类型与数学归纳法']
old=['01-01','01-02','01-03','01-letters','01-04','01-05','02-06','02-01','02-nested','02-pass-id','02-fixed','02-05','02-03','02-two-modes']
ids=[]
def keep(k,req=None):
 d=read(k);d['chapter']['title']=chapters[d['chapter']['id']]
 if req:d['requires']=[req]
 save(k,d);ids.append(k)
for k in old:keep(k)
prev=old[-1]
def b(x):return ('bind',x)
def a(f,x):return ('app',f,x)
def pair(x,y):return ('pair',x,y)
def el(f,g,h):return a(('either',f,g),h)
def no(x):return ('absurd',x)
def circuit(expr):
 nodes=[];links={}
 def go(x,env):
  if isinstance(x,int):return 's'+str(x)
  if isinstance(x,str):return env[int(x)]
  k,*args=x;i=str(len(nodes));nodes.append(dict(id='p'+i,kind=k))
  for j,arg in enumerate(args):
   if arg is not None:links['p'+i+'.'+str(j)]=go(arg,(['l'+i]+env) if k=='bind' else env)
  return 'p'+i
 links['t0.0']=go(expr,[])
 return dict(nodes=nodes,links=links,uid=len(nodes),pos={})
# Leave the contradiction open so the optional theorem is never required.
def refutation(contradiction=None):
 return el(b('0'),b(no(contradiction)),('em',))
def scaffold(t):
 t['initialBoard']=circuit(refutation())
 t['presentation']['trayClosed']=True
 tools=t['components']['recommended']
 tools.sort(key=lambda k:k not in ('app','contra'))
 return t
prop='(P Q R : Prop)'
types='(A B : Type)'
pred='(A : Type) (P : A → Prop) (R : Prop)'
def task(ctx,inputs,goal,tree,objective,hint,tip,unlock='',start=0,other=None):
 def case(ctx,inputs,goal):
  return dict(context=ctx,inputs=[dict(id='s'+str(i),term=n,type=t,role='constant' if '.' in n or n.isdecimal() or n in ['And','true','false'] else 'given') for i,(n,t) in enumerate(inputs)],outputs=[dict(id='t0',type=goal)])
 ref=circuit(tree)
 init=dict(nodes=ref['nodes'][:start],uid=start,pos={},links={k:v for k,v in ref['links'].items() if start and v.startswith('p') and int(v[1:])<start})
 first=case(ctx,inputs,goal)
 def rename(m):return dict(P='U',Q='V',R='W',A='D',B='E',C='F',x='u',y='v',n='m',a='d',b='e',f='fn',S='L',T='M')[m[0]]
 second=case(*other) if other else json.loads(re.sub(r'\b[PQRABCxynabfST]\b',rename,json.dumps(first,ensure_ascii=False)))

 return dict(**first,additionalCases=[second] if first!=second else [],components=dict(unlock=unlock.split(),recommended=list(dict.fromkeys(n['kind'] for n in ref['nodes']))),initialBoard=init,referenceAnswer=ref,objective=objective,hints=[hint,tip],presentation=dict(mode='proof',layout='auto'))
def level(k,title,concept,formula,intro,outro,*tasks,optional=False,reward=None,req=None):
 global prev
 for i,t in enumerate(tasks):
  targets={'07-price':'price','07-bool':'choose {0} {1}','07-select':'not','07-rec':'rec {0} {1}','07-iterate':'iterate {1} {0}'}
  for case in [t,*t['additionalCases']]:
   if k in targets:case['outputs'][0]['term']=targets[k].format(*(g['term'] for g in case['inputs']))
   if k=='09-quot' and case['outputs'][0]['type'].startswith('Quot '):
    case['outputs'][0]['term']='lift '+case['inputs'][0]['term'].split()[-1]
  t.update(taskId=str(i+1),introHeading=concept,intro=intro if not i else '',example=formula,outro=outro if i==len(tasks)-1 else '',introFigure=dict(items=[dict(icon='type',label=concept,description=chapters[chapter])],links=[],caption=formula))
  if k=='09-quot' and i==1:t['introFigure']['caption']=t['example']='lift f (Quot.mk R x) = f x'
 d=dict(version=2,id=k,series=dict(id=1,title='数学基础'),chapter=dict(id=chapter,title=chapters[chapter]),title=title,encyclopedia=dict(title=concept,formula=formula,definition=intro+' '+outro),tasks=tasks,requires=[req or prev],teaches=[])
 if optional:d['optional']=True
 else:prev=k
 if reward:d['proves']=[reward]
 ids.append(k);save(k,d)
chapter=3
for k in ['03-01','03-elim','04-03-reverse','03-project','03-02','03-03','03-04','03-06']:keep(k)
prev='03-04'
level('03-cases','殊途同归','析取消去','(P → R) → (Q → R) → (P ∨ Q → R)','已知 P ∨ Q。若从 P 能推出 R，从 Q 也能推出 R，就可以分类讨论，证明 R。','分类讨论要求覆盖每种可能。两个分支的假设各自独立，结论必须相同。',
 task(prop,[('f','P → R'),('gq','Q → R')],'P ∨ Q → R',('either',0,1),'构造从析取到共同结论的规则。','比较两条规则的返回类型。','分类讨论的两个输入分别接收左、右分支规则。','either'),
 task(prop,[('h','Q ∨ P'),('f','P → R'),('gq','Q → R')],'R',el(2,1,0),'证明共同结论。','观察两侧的排列顺序。','把分类讨论产生的函数应用于给定的析取。'))
level('03-false','不可能的前提','真与假','True.intro ∶ ⊤','⊤ 表示恒真，有一个标准证明。⊥ 表示恒假，没有构造器。把一个条件作为假设，只是在讨论它成立时会怎样。','爆炸定理说，从矛盾 ⊥ 可以推出任意命题 P。证明 ⊥ → P 并不意味着已经证明了 ⊥。',
 task(prop,[('True.intro','True'),('h','P')],'P ∧ True',pair(1,0),'证明两个条件同时成立。','⊤ 的证明已经给出。','用「合并条件」，注意两份证明的顺序。'),
 task(prop,[],'False → P',b(no('0')),'证明给定条件句。','「爆炸定理」需要一份矛盾的证明。','把假设 ⊥ 接到「爆炸定理」，再把输出接到函数体。','absurd'))
facts=[('hp','P'),('hn','P → False')]
warmup=task(prop,facts,'False',a(1,0),'从 P 和 ¬P 推出矛盾，仅需使用函数应用。','看一看 ¬P 展开后需要什么输入。','把 ¬P 接到函数端，把 P 接到参数端。')
explode=task(prop,facts,'Q',no(a(1,0)),'用刚才得到的矛盾证明 Q，仅需再接一个「爆炸定理」。','哪个元件能接受 ⊥？','把「导出矛盾」的输出接入「爆炸定理」，再接到目标。')
explode['initialBoard']=circuit(a(1,0))
del explode['initialBoard']['links']['t0.0']
level('03-neg','自相矛盾','否定','¬P ≡ P → ⊥','¬P 读作“非 P”。证明 ¬P，就是给出一个函数，它接收 P 的证明，返回矛盾 ⊥。把 ¬P 接到「函数应用」的函数端，看看另一个输入端需要什么。','没有找到 P 的证明，和已经证明 ¬P，是两件不同的事。',
 warmup,explode,
 task(prop,[('h','P ∧ (P → False)')],'False',a(('right',0),('left',0)),'从一份合取中找出相互矛盾的两个条件。','同一份合取可以重复使用。','把右边的规则应用到左边的事实。'))
d=read('03-neg')
warmup,explode,original=d['tasks']
warmup.update(taskId='warmup',preparation=True,outro='你把 ¬P 当作函数，把 P 的证明当作参数，得到了 ⊥。',
 introFigure=dict(items=[dict(icon='type',label='¬P',description='否定'),dict(icon='app',label='P → ⊥',description='函数')],links=['≡'],caption='给它 P 的证明，就会得到矛盾。'))
explode.update(taskId='explode',preparation=True,outro='函数应用得到矛盾，爆炸定理再从矛盾推出 Q。')
original['taskId']='1'
save('03-neg',d)
level('03-contra','逆向的否定','逆否推理','(P → Q) → (¬Q → ¬P)','已知 P → Q。若再假设 ¬Q，那么 P 成立会导致什么矛盾？','逆否推理的这个方向无需经典公理。反向一般涉及双重否定律。',
 task(prop,[('f','P → Q'),('nq','Q → False')],'P → False',b(a(1,a(0,'0'))),'证明前提不成立。','把否定看成一条普通规则。','在局部假设下依次应用两条规则。'),reward='contra')
level('03-iff','来回两条路','逻辑等价','P ↔ Q ≡ (P → Q) ∧ (Q → P)','证明 P 和 Q 等价，需要分别证明 P → Q 和 Q → P。','等价允许在两个方向传递证明。单向蕴含通常无法反转。',
 task(prop,[],'(P ∧ P → P) ∧ (P → P ∧ P)',pair(b(('left','0')),b(pair('0','0'))),'证明重复同一条件不改变真假。','两个方向各自有自己的假设。','一边取出一份证据，另一边重复使用同一份证据。',start=1))
level('03-morgan','否定析取','德摩根定律','¬(P ∨ Q) ↔ (¬P ∧ ¬Q)','否定 P ∨ Q，意味着 P 和 Q 都不能成立。怎样分别证明这两个否定？','这两个方向都能构造性地证明。把“或”换成“且”，情况会发生变化。',
 task(prop,[('h','P ∨ Q → False')],'(P → False) ∧ (Q → False)',pair(b(a(0,('inl','0'))),b(a(0,('inr','0')))),'证明两侧都不成立。','两份否定可以分开考虑。','在每个假设下构造相应的析取，再应用已知否定。'),
 task(prop,[('h','(P → False) ∧ (Q → False)')],'P ∨ Q → False',('either',('left',0),('right',0)),'证明析取不成立。','两个否定有共同的返回类型。','把两条规则分别交给分类讨论。'),optional=True)
level('03-mirror','交换析取','析取与分支','P ∨ Q → Q ∨ P','同一句话里，调换两个选项的位置，改变了证据的写法。左边和右边的标记有意义，即使两边写的是同一个命题。','两个分支各自保留了原有的证据。变化的是标记，命题本身没有丢失。',
 task('(P : Prop)',[],'P ∨ P → P',('either',b('0'),b('0')),'证明两种可能指向同一个结论。','两条路各自已经给了什么？','两边都能原样交还收到的证据。也可以复用同一条规则。'),
 task('(P Q : Prop)',[],'P ∨ Q → Q ∨ P',('either',b(('inr','0')),b(('inl','0'))),'证明交换两种可能后结论依然成立。','交换析取的左右两侧后，P 的证明仍然证明 P。','留意 P 在入口和出口分别处在哪一侧。'),optional=True)
chapter=4
keep('04-01',prev)
for k in ['04-02','04-03','04-06']:keep(k)
prev='04-03'
level('04-open','匿名的见证','使用见证','(∃ x, P x) → (∀ x, P x → R) → R','已知 ∃ x, P x。若对任意满足 P 的 x 都能推出同一个结论 R，就能证明 R。','处理见证时可以使用它满足条件的证据。离开局部讨论后，结论不能偷偷引用那位匿名对象。',
 task(pred,[('e','∃ x : A, P x'),('rule','∀ x : A, P x → R')],'R',('unpack',0,1),'证明与见证身份无关的结论。','一条规则对所有见证都有效。','把存在证明和通用处理规则分别接到「使用见证」。','unpack'))
level('04-none','无人例外','量词与否定','¬(∃ x, P x) ↔ ∀ x, ¬P x','不存在满足 P 的对象，等价于每个对象都不满足 P。','这里的等价不要求对象类型非空，也无需排中律。',
 task(pred,[('h','(∃ x : A, P x) → False')],'∀ x : A, P x → False',b(b(a(0,('witness','1','0')))),'证明每个对象都不满足条件。','一个反例需要对象和证据。','把两层局部输入交给「给出见证」，再应用已知规则。',start=1),
 task(pred,[('h','∀ x : A, P x → False')],'(∃ x : A, P x) → False',b(('unpack','0',0)),'证明不存在满足条件的对象。','结论是在否定整个存在命题。','假设存在证明，再以给定规则消去见证。'))
level('04-dependent','各有其证','量词顺序','∀ x, ∃ y, x = y','对每个 x 都能找到一个与它相等的 y。这个 y 可以随 x 改变。','在 Bool 中，每个值都与自身相等，却没有一个值同时等于 true 和 false。这给出了交换混合量词失败的反例。',
 task('(A : Type)',[],'∀ x : A, ∃ y : A, x = y',b(('witness','0',('refl','0'))),'为每个对象证明存在与它相等的对象。','这里的见证可以随对象而变。','同一局部输入既能作见证，也能构造自反等式。'),optional=True)
d=read('04-dependent')
counter=task('',[('true','Bool'),('false','Bool'),('Bool.noConfusion','true = false → False')],'(∃ y : Bool, ∀ x : Bool, x = y) → False',b(('unpack','0',b(b(a(2,('trans',a('0',0),('symm',a('0',1)))))))),'证明没有一个布尔值等于所有布尔值。','true 和 false 不可能相等。','消去存在假设。对局部全称证据分别代入两个布尔值，把等式串成矛盾。',start=3)
level('04-carry','匿名的接力','存在量词的单调性','(∃ x, P x) → ∃ x, Q x','已知存在满足 P 的对象，并且每个满足 P 的对象都满足 Q。怎样证明存在满足 Q 的对象？','见证只在局部出现。结论 ∃ x, Q x 说明存在满足 Q 的对象，无需指定它是哪一个。',
 task('(A : Type) (P Q : A → Prop)',[('e','∃ x : A, P x'),('f','∀ x : A, P x → Q x')],'∃ x : A, Q x',('unpack',0,b(b(('witness','1',a(a(1,'1'),'0'))))),'证明存在满足 Q 的对象。','两份名单中的人可以是同一个。','关注见证有效的局部范围，在它离开之前把新的证据和见证放在一起。'),optional=True)
chapter=5
keep('05-subst',prev)
for k in ['05-refl','05-symm','05-trans','04-04','05-congr','05-chain']:keep(k)
prev='05-congr'
level('05-def','算出来的相同','定义等价','id x ≡ x','恒等函数满足 id x 按定义计算为 x。画布保留原目标，检查时会展开这个基本定义。','可以计算到同一形式的表达式能直接使用自反性。一般的命题等式则需要证据。',
 task(types,[('a','A')],'id a = a',('refl',0),'证明目标等式。','先在心里计算左端。','计算后两边都是给定对象。'),
 task(types,[('a','A'),('b','A'),('h','a = b')],'id b = a',('symm',2),'证明两个表达式相等。','计算后还剩哪两个对象？','把已知等式反向。'))
level('05-counter','同一个见证','混合量词的反例','¬∃ y ∶ Bool, ∀ x ∶ Bool, x = y','布尔类型有两个不同的值。Bool.noConfusion 在这里表示 true 与 false 不相等。','每个值都可以选择自己作为见证。但如果要求所有值共用同一个见证，就会得到矛盾。',counter,optional=True)
level('05-places','只换一处','代换的作用位置','x = y → R x x → R y x','在 R x x 中，x 出现了两次。已知 x = y，可以只替换第一个位置，得到 R y x。','等式可以只改写选定位置。接线提供完整目标时，代换位置也能由目标确定。',
 task('(A : Type) (R : A → A → Prop) (x y : A)',[('e','x = y'),('h','R x x')],'R y x',('subst',0,1),'证明关系对指定的两个对象成立。','两个位置的原值相同，目标中还相同吗？','比较关系的第一个位置。先接出目标，也能给出需要保留的位置。'),
 task('(A : Type) (R : A → A → Prop) (x y : A)',[('e','x = y'),('h','R x x')],'R x y ∧ R y x',pair(('subst',0,1),('subst',0,1)),'证明关系的两个方向都成立。','同一条已知事实可以支撑两种读法。','两份结论中各有一处保留了原名。'),optional=True)
chapter=6
level('08-em','两种立场','排中律','P ∨ ¬P','在一个数学体系里，直接接受、用作推理起点的命题叫作公理。有些经典逻辑体系把排中律当作公理。它说，对任意命题 P，P 和 ¬P 至少有一个成立。','在 Lean 中，排中律是从其他公理证明的定理。使用这张卡片无需提供前提，它也不会告诉你究竟哪一边成立。',
 task(prop,[],'P ∨ (P → False)',('em',),'用排中律证明 P 或 ¬P 成立。','你不需要选出成立的那一边。','排中律卡片只有输出端口。把它接到目标，就能确定这里讨论的是 P。','em'))
level('08-conflict','不能同时成立','使用双重否定','¬¬P → ¬P → ⊥','¬P 表示 P → ⊥。再否定一次，¬¬P 就表示 ¬P → ⊥。现在手里有 ¬¬P 和 ¬P，试试怎样把它们用在一起。','¬¬P 接收 ¬P，输出 ⊥。下一关，试着自己构造这条规则。',
 task(prop,[('nn','(P → False) → False'),('np','P → False')],'False',a(0,1),'用 ¬¬P 和 ¬P 导出矛盾。','两条规则都能输出 ⊥，哪条接收 ¬P？','用函数应用，把 ¬¬P 当作函数，¬P 当作参数。'))
level('08-intro','再否定一次','双重否定引入','P → ¬¬P','上一关直接给了你 ¬¬P。这次只给你 P 的证明。假设 ¬P 成立，你能导出矛盾吗？','从 P 推出 ¬¬P 只用到了函数抽象和函数应用。这个方向不需要排中律。',
 task(prop,[('hp','P')],'(P → False) → False',b(a('0',0)),'已知 P，证明 ¬¬P。','把 ¬¬P 展开成 ¬P → ⊥，先假设 ¬P。','假设 ¬P 是一条从 P 到 ⊥ 的规则。把已知的 P 交给它。'))
level('08-branch','不可能的分支','从矛盾得到分支结论','¬¬P → (¬P → P)','已知 ¬¬P。如果分类讨论遇到 ¬P 这一支，就会产生矛盾。这个分支仍然需要交出 P 的证明。','你已经构造了 ¬P → P。下一关，试试怎样把两种情况合起来，得到共同的结论。',
 task(prop,[('nn','(P → False) → False')],'(P → False) → P',b(no(a(0,'0'))),'构造从 ¬P 到 P 的规则。','用函数抽象假设 ¬P，再把这份假设交给已知的 ¬¬P，导出矛盾。','爆炸定理能把 ⊥ 变成这一支需要的 P。'))
level('08-cases','无论真假','用排中律分类讨论','(P → Q) → (¬P → Q) → Q','如果 P 成立，你能推出 Q。如果 P 不成立，你也能推出 Q。怎样把这两条规则合起来，直接得到 Q？','分类讨论把两条规则合成 P ∨ ¬P → Q。排中律恰好提供了这条规则需要的输入。',
 task(prop,[('f','P → Q'),('g','(P → False) → Q')],'Q',el(0,1,('em',)),'用两条规则证明 Q。','分类讨论的两个分支分别处理 P 和 ¬P。','用函数应用把排中律的输出交给分类讨论产生的函数。',start=1))
level('08-dne','无法否定','双重否定消去','¬¬P → P','上一关的两个分支都能推出 Q。这次要从 ¬¬P 推出 P。假设 P 时可以直接得到 P，假设 ¬P 时，想想「不可能的分支」里是怎么做的。','从 P 到 ¬¬P 无需排中律。反过来从 ¬¬P 得到 P，这次用到了排中律。以后可以直接使用双重否定律卡片。',
 task(prop,[('nn','(P → False) → False')],'P',el(b('0'),b(no(a(0,'0'))),('em',)),'从双重否定中证明原命题。','把排中律接到函数应用的参数端口。分类讨论需要 P → P 和 ¬P → P 两条规则。','用两张函数抽象卡片。假设 P 时直接返回它，假设 ¬P 时用 ¬¬P 导出矛盾，再用爆炸定理。',start=2),optional=True,reward='dne')
level('08-refute','反证法','经典反证','(¬P → Q) → ¬Q → P','已知假设 ¬P 会推出 Q，但手里又有 ¬Q。排中律的两个分支已经接好，试着在 ¬P 这一支导出矛盾。','假设 ¬P 会导出矛盾，所以 ¬¬P 成立。用排中律就能得到 P。完成「无法否定」挑战后，也可以直接用双重否定律卡片完成最后一步。',
 scaffold(task(prop,[('f','(P → False) → Q'),('nq','Q → False')],'P',refutation(a(('contra',0,1),'0')),'用反证法证明 P。','把 ¬P → Q 和 ¬Q 交给逆否推理，可以得到什么？','用函数应用把假设 ¬P 交给 ¬¬P，将得到的矛盾接到爆炸定理。')))
level('08-deny','否定两种可能','否定析取的一支','¬(P ∨ ¬P) → ¬P','接下来暂时不用排中律和双重否定律。假如有人否定了整个 P ∨ ¬P，单凭 P 就能与他的说法发生矛盾。','从否定整个析取的假设中，你得到了 ¬P。它恰好又是这个析取的另一支。',
 task(prop,[('deny','(P ∨ (P → False)) → False')],'P → False',b(a(0,('inl','0'))),'从 ¬(P ∨ ¬P) 推出 ¬P。','先假设 P。要制造矛盾，已知的规则需要什么输入？','用「补充右支」把 P 扩成 P ∨ ¬P，再交给已知的规则。'))
level('08-equivalence','原则之间','经典原理的等价性','¬¬(P ∨ ¬P)','继续禁用这两张经典逻辑卡片。假设 P ∨ ¬P 不成立，上一关告诉你怎样得到 ¬P。能用它再构造一次 P ∨ ¬P 吗？','假如所有命题都能消去双重否定，就能恢复排中律。两个方向合起来说明了这两项原则作为一般规则的等价性。',
 task(prop,[],'((P ∨ (P → False)) → False) → False',b(a('0',('inr',b(a('1',('inl','0')))))),'在构造性规则下证明排中律的双重否定。','若两个分支都不可能，肯定分支的不可能本身意味着什么？','假设整个析取不成立。假设 P，用「补充右支」构造析取并导出矛盾，得到 ¬P，再把这份否定送入「补充左支」。',start=1),optional=True)
level('08-morgan','至少一处落空','经典德摩根律','¬(P ∧ Q) → ¬P ∨ ¬Q','现在可以再次使用排中律。已知 P 和 Q 不能同时成立。试着只对 P 分类讨论，找出每种情况下哪个条件不成立。','对第一项使用排中律，便能在两个分支中分别指出不成立的一侧。',
 task(prop,[('h','P ∧ Q → False')],'(P → False) ∨ (Q → False)',el(b(('inr',b(a(0,pair('1','0'))))),b(('inl','0')),('em',)),'证明至少一个条件不成立。','只需对一个条件区分情形。','若第一项成立，假设第二项会导致矛盾。若第一项不成立，可直接用「补充右支」。',start=2),optional=True)
chapter=7
sets='(A : Type) (S T : A → Prop)'
level('09-member','属于','集合与谓词','x ∈ S ≡ S x','集合可以用成员资格来描述。S 给每个对象指定一个命题，S x 的证据表示 x 属于 S。','每个成员都符合另一个条件，就是集合的包含关系。',
 task(sets,[('a','A'),('ha','S a'),('sub','∀ x : A, S x → T x')],'T a',a(a(2,0),1),'证明给定对象属于第二个集合。','包含关系对所有对象都有效。','先代入对象，再给出成员证据。'))
level('09-meet','共同的成员','交集与并集','(S ∩ T) x ≡ S x ∧ T x','按交集的定义，x ∈ S ∩ T 表示 x 同时属于 S 和 T，写作 S x ∧ T x。要证明 S ∩ T ⊆ S，只需任取 x，从这个合取命题推出 S x。','把包含关系写成全称条件句，集合推理就能复用命题逻辑里的定理。',
 task(sets,[],'∀ x : A, S x ∧ T x → S x ∨ T x',b(b(('inl',('left','0')))),'证明交集包含于并集。','任取对象以后，只剩关于两个命题的推理。','从合取中任选一侧，再引入析取。',start=1))
level('06-inj','不会混淆的输入','单射','Injective f ≔ ∀ x y, f x = f y → x = y','单射只允许相同输入得到相同输出。检验这条性质时，讨论从两个看似相同的输出开始。','恒等函数的单射性由定义计算得到。一般函数即使每个输入都有唯一输出，也可能不是单射。',
 task('(A : Type)',[],'∀ x : A, ∀ y : A, id x = id y → x = y',b(b(b('0'))),'证明恒等函数是单射。','尝试展开恒等函数。','任取两个输入，再假设输出相等。该假设本身就是所需证据。',start=1))
level('06-embed','可撤销的操作','左逆与单射','g ∘ f = id → Injective f','如果一种编码有可靠的解码办法，两个不同的原文就不能共享同一个编码。','一个左逆足以保证单射。这里只使用了两个输入处的还原等式。',
 task('(A B : Type) (f : A → B) (x y : A)',[('g','B → A'),('e','f x = f y'),('h','g (f x) = x'),('k','g (f y) = y')],'x = y',('trans',('symm',2),('trans',('congr',0,1),3)),'证明两个原始输入相等。','相等的编码经过解码后仍然相等。','用函数保等处理编码等式，再把两条还原关系串起来。'),optional=True)
level('09-map','找得到原像','满射与双射','∀ y, ∃ x, f x = y','每个输出都有原像的函数称为满射。兼具单射和满射的函数叫作双射。','恒等函数既是单射，也是满射，因此是双射。',
 task('(A : Type)',[],'∀ y : A, ∃ x : A, id x = y',b(('witness','0',('refl','0'))),'证明恒等函数是满射。','计算恒等函数后，还需要怎样的输入？','把任取的输出作为见证，使用自反性。'))
level('09-relation','相同的函数值','等价关系','x ∼ y ≡ f x = f y','等价关系满足自反性、对称性和传递性。按函数值是否相等来定义关系，就能得到一个等价关系。','不同的输入可以有相同的函数值。函数值相同的输入属于同一个等价类。',
 task('(A B : Type)',[('f','A → B'),('x','A')],'f x = f x',('refl',a(0,1)),'证明每个对象与自身相关。','这里比较的是函数值。','对函数值构造自反性。'),
 task('(A B : Type) (f : A → B) (x y : A)',[('h','f x = f y')],'f y = f x',('symm',0),'证明这一关系对称。','函数值的等式可以反读。','使用等式对称性。'),
 task('(A B : Type) (f : A → B) (x y z : A)',[('h','f x = f y'),('k','f y = f z')],'f x = f z',('trans',0,1),'证明这一关系可以传递。','中间函数值相同。','按共同函数值串起两份等式。'))
rel='(A B : Type) (R : A → A → Prop) (f : A → B)'
level('09-quot','换一个代表','商类型与良定义','R x y → f x = f y','商类型把相关对象视为同一个类。给类指定一个值时，随手挑选哪个代表都必须得到同样的答案。画布用 R x y 表示两者相关。','相容性证明说明可以忽略代表的差别。Quot.lift 把原来的函数和相容性证明合成商类型上的函数。',
 task(rel,[('h','∀ x : A, ∀ y : A, R x y → f y = f x')],'∀ x : A, ∀ y : A, R x y → f x = f y',b(b(b(('symm',a(a(a(0,'2'),'1'),'0'))))),'证明相关的任意两个代表具有相同的函数值。','已知的等式方向与所需方向相反。','依次代入两个对象和关系证据，再把等式反向。',start=2),
 task(rel,[('Quot.lift f','(∀ x : A, ∀ y : A, R x y → f x = f y) → Quot R → B'),('ok','∀ x : A, ∀ y : A, R x y → f x = f y')],'Quot R → B',a(0,1),'用 Quot.mk R x 表示 x 所在的类。定义 lift f，使 lift f (Quot.mk R x) = f x。','整份相容性证明也是一个项。','用函数应用把相容性证明交给提升规则。'))
level('09-chain','看不见的中间人','等价类中的推理','x ∼ y → y ∼ z → x ∼ z','把先后两次更换代表的过程合在一起，有时会遇到方向相反的记录。','先传递再做函数保等，或者分别做函数保等再传递，两条路线都有效。',
 task('(A B C : Type) (f : A → B) (x y z : A)',[('k','B → C'),('h','f y = f x'),('l','f y = f z')],'k (f x) = k (f z)',('congr',0,('trans',('symm',1),2)),'证明更换代表后，复合函数的值不变。','从共同函数值出发比较两边。','反转第一式后串起两式，再用函数保等。'),optional=True)
level('09-final','只看等价类','复合映射的良定义','R x y → k (f x) = k (f y)','有时我们希望忽略个体的差别，只研究它所在的类。后续的计算能否一直尊重这个约定？','从任取对象、临时假设到函数保等，你已经能证明一条规则适用于整类对象。下一章将从有限分类讨论过渡到自然数归纳。',
 task(rel+' (C : Type)',[('k','B → C'),('h','∀ x : A, ∀ y : A, R x y → f x = f y')],'∀ x : A, ∀ y : A, R x y → k (f x) = k (f y)',b(b(b(('congr',0,a(a(a(1,'2'),'1'),'0'))))),'证明任意更换相关代表都不会改变复合映射的值。','先比较函数值，再考虑作用在函数值上的函数。','任取两个对象并假设它们相关。对已知规则依次应用这三个输入，再使用函数保等。',start=1))
chapter=8
level('07-option','有与无','类型构造器','Option A ≔ none | some a','可能失败的计算需要一种表达缺失的方式。Option 接受类型 A，产生一个新类型。none 表示缺失，some 则保存一个 A 类型的值。','Option 作用于类型，Option.some 作用于数据。类型构造器和数据构造器工作在不同的层次。',
 task('(A : Type)',[('a','A'),('Option.some','A → Option A')],'Option A',a(1,0),'构造一个包含所给数据的可选值。','构造器的箭头左侧写着所需的数据类型。','把构造器当作函数应用到给出的项。'))
prices=[('2','Nat'),('7','Nat')]
fare=task('',prices+[('false','Bool')],'Nat',a(('choose',0,1),2),
 '用同一套接线算出运费。关掉加急开关时收 2 元，打开时收 7 元。',
 '「布尔分支」的两个输入都是运费。开关要接到哪里？','把 2 接到 false 分支，7 接到 true 分支。把开关接到「函数应用」的参数端。','choose',start=2,
 other=('',prices+[('true','Bool')],'Nat'))
fare.update(taskKind='construction',behavior='fare',sample=dict(label='普通配送（false）',expected=[2]))
fare['additionalCases'][0]['sample']=dict(label='加急配送（true）',expected=[7])
fare['presentation']['trayClosed']=True
level('07-fare','条件选择','布尔值','false → 2 元　·　true → 7 元',
 '寄件机用布尔值（Bool）记录是否加急。false 表示普通配送，true 表示加急配送。切换「案例」，看看开关和运费有什么变化。',
 '「布尔分支」先把两种运费组成一条规则。「函数应用」再把开关的值交给这条规则，算出本次运费。',fare)
price=task('',prices,'Bool → Nat',('choose',0,1),
 '定义运费函数 price。输入 false 时返回 2，输入 true 时返回 7。',
 '这次还没有人寄件。目标 Bool → Nat 要你交出什么？','把两种运费接到「布尔分支」，直接将它输出的函数接到目标。')
price.update(taskKind='definition',behavior='price')
level('07-price','构造选择函数','布尔分支','price false = 2　·　price true = 7',
 '这次先给寄件机设好运费。寄件人稍后才会操作开关，所以目标是一个等待输入的函数 Bool → Nat。','只要规定 false 和 true 各自返回什么，就定义了一个完整的函数。Lean 可以用 match 分别写出这两种情况。',price)
flip=task('',[('false','Bool'),('true','Bool')],'Bool → Bool',('choose',1,0),
 '定义取反函数 not，让 false 变成 true，让 true 变成 false。',
 '假值分支表示输入是 false 时要返回的值。','把 true 接到假值分支，把 false 接到真值分支。')
flip.update(taskKind='definition',behavior='flip')
level('07-select','布尔取反','模式匹配','not false = true　·　not true = false',
 '按一下按钮，关着的开关要打开，开着的开关要关闭。这次两个分支返回的都是布尔值。','按输入的不同情况分别给出结果，叫作模式匹配。分支的名字说明输入是什么，接入的值决定输出是什么。',flip)
choice=task('(A : Type)',[('a','A'),('b','A')],'Bool → A',('choose',0,1),
 '给定任意类型 A 的两个值 a 和 b。定义选择函数，输入 false 时返回 a，输入 true 时返回 b。',
 '试着把 a 和 b 看成之前的两种运费。','把 a 接到假值分支，把 b 接到真值分支。两个分支的结果类型都是 A。',other=('(D : Type)',[('a','D'),('b','D')],'Bool → D'))
choice.update(taskKind='definition',behavior='branches')
level('07-bool','任意类型的选择','通用选择函数','choose a b false = a　·　choose a b true = b',
 '运费函数返回自然数，取反函数返回布尔值。如果把结果类型写成 A，同一套接线还能用吗？','给定 a 和 b 后，choose a b 的类型就是 Bool → A。它对应 Lean 的 Bool.rec，先给出 false 和 true 两个分支，再等待布尔输入。',choice)
level('07-rec','从零开始','自然数递归','rec a step 0 = a　·　rec a step (n + 1) = step n (rec a step n)','自然数有零和后继两种形式。计算后继处的结果时，可以利用前一个位置的计算结果。','递归在这里由更小的前驱支撑。构造函数时无须列出无限个值。',
 task('(A : Type)',[('a','A'),('step','Nat → A → A')],'Nat → A',('recur',0,1),'定义递归函数，使 rec a step 0 = a，rec a step (n + 1) = step n (rec a step n)。','初值和递推规则的类型不同。','把初值与递推规则交给自然数递归。','recur'))
level('07-iterate','重复任意次','迭代','iterate f a 0 = a　·　iterate f a (n + 1) = f (iterate f a n)','每迭代一次，就对上一步的结果应用一次 f。迭代次数是自然数，迭代结果与初值属于同一类型。','递归步骤可以忽略前驱编号，只更新状态。两层假设里学到的弱化在这里重新出现。',
 task('(A : Type)',[('a','A'),('f','A → A')],'Nat → A',('recur',0,b(b(a(1,'0')))),'从 a 开始，每步应用一次 f。要求 iterate f a 0 = a，iterate f a (n + 1) = f (iterate f a n)。','递推步骤额外收到一个步数。','在两层抽象中把状态交给更新函数，步数可以闲置。',start=1))
level('07-induct','无限多份证据','归纳原理','P 0 → (∀ n, P n → P (n+1)) → ∀ n, P n','递归逐步构造数据，归纳逐步构造证据。证据所对应的命题会随着自然数改变。','归纳步骤只能使用前驱处的归纳假设。没有基础情形，递推关系可能永远没有起点。',
 task('(P : Nat → Prop)',[('step','∀ n : Nat, P n → P (Nat.succ n)'),('base','P 0')],'∀ n : Nat, P n',('induction',1,0),'证明所有自然数都满足给定谓词。','留意零和后继各需要什么。','基础情形在左，归纳步骤在右。','induction'))
level('07-invariant','不变的性质','归纳不变量','P n → Q n → P (n+1)','有些不变量每次推进都需要额外的外部条件。例如每一步运算都必须满足安全约束。','辅助条件可以来自一个独立的全称命题。下一系列将用数学归纳法证明自然数的运算规律。',
 task('(P Q : Nat → Prop)',[('base','P 0'),('step','∀ n : Nat, Q n → P n → P (Nat.succ n)'),('aux','∀ n : Nat, Q n')],'∀ n : Nat, P n',('induction',0,b(a(a(1,'0'),a(2,'0')))),'证明给定性质对所有自然数成立。','在同一个位置比较辅助条件和推进规则。','分别代入任取的编号，先提供辅助证据，剩余的条件句就是该位置的归纳步骤。',start=1),optional=True)
for key,spec in [('07-rec','rec'),('07-iterate','iterate')]:
 d=read(key);d['tasks'][0]['behavior']=spec;save(key,d)
for key in ['08-deny','08-equivalence']:
 d=read(key);d['tasks'][0]['components']['disabled']=['em','dne'];save(key,d)
# Keep the arithmetic manifest when rebuilding only the first series.
if __name__=='__main__':
 ids.extend(Path(k).stem for k in read('index') if k.startswith('arithmetic/'))
 publish(ids)
