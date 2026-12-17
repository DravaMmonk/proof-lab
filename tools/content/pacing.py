"""Final teaching pass. Keep original task IDs for saves and Lean references."""
def polish(read,save,t,circuit):
 def app(f,*xs):
  for x in xs:f=('app',f,x)
  return f
 def bind(x):return ('bind',x)
 def pair(x,y):return ('pair',x,y)
 def before(key,step,insight):
  d=read(key);tasks=d['tasks'];old=tasks[0]
  if old['presentation'].get('showTerms'):step['presentation']['showTerms']=True
  else:step['presentation'].pop('showTerms',None)
  step.update(taskId='warmup',preparation=True,intro=old['intro'],introHeading=old['introHeading'],
    introFigure=dict(items=[dict(icon='type',label=old['introHeading'],description=d['chapter']['title'])],links=[],caption=step['objective']),
    example=step['outputs'][0]['type'],outro=insight)
  old['intro']=''
  save(key,{**d,'tasks':[step]+tasks})
 def change(key,index,q):
  d=read(key);u=d['tasks'][index];u.update(q)
  u['example']=q['outputs'][0]['type']
  u['introFigure']['caption']=u['example']
  save(key,d)
 # Work out the repeated subproblem before introducing the second direction.
 before('03-iff',t('(P : Prop)',[],'P → P ∧ P',bind(pair('0','0')),'证明一个条件成立时，它与自身的合取也成立。','两个位置需要的条件有什么不同？','同一份证据可以使用多次。'),
  '合取的两个位置各需要一份证据，但两份证据可以来自同一个假设。')
 change('04-dependent',0,t('(A : Type) (P : A → Prop)',[('allP','∀ z : A, P z')],'∀ x : A, ∃ y : A, x = y ∧ P y',
  bind(('witness','0',pair(('refl','0'),app(0,'0')))),'证明每个对象都等于某个满足 P 的对象。','读一遍见证必须满足的两项条件。','等式约束了见证的选择。已知性质对哪些对象成立？'))
 d=read('04-dependent');d['encyclopedia']['formula']=d['tasks'][0]['example'];save(d['id'],d)
 before('09-quot',t('(A B : Type) (R : A → A → Prop) (f : A → B) (x y : A)',[('h','R x y'),('rule','∀ u : A, ∀ v : A, R u v → f v = f u'),('x','A','x'),('y','A','y')],'f x = f y',('symm',app(1,2,3,0)),'证明这两个代表具有相同的标签。','关系证据中的两个对象有先后顺序。','比较标签等式的方向。'),
  '这一对代表已经有名字。要让标签成为整个等价类的属性，还需要对任意一对相关代表作出保证。')
 before('s2-1-all',t('(P Q : Nat → Prop)',[('n','Nat'),('now','P n'),('first','∀ n : Nat, P n → Q n'),('last','∀ n : Nat, Q n → P (Nat.succ n)')],'P (Nat.succ n)',app(3,0,app(2,0,1)),'证明下一格也满足 P。','此时已知的是哪一格的性质？','两条规则中出现的 n 可以指同一格。'),
  '从任意一格走到下一格的论证可以重复使用。归纳还需要一个确定的起点。')
 before('s2-3-min',t('(P : Nat → Prop)',[('e','∃ n : Nat, P n'),('down','Q.Falls P'),('Q.descent P','Q.Falls P → (∃ n : Nat, P n) → False','无穷递降')],'False',app(2,1,0),'证明非空与严格递降不能同时成立。','Q.Falls P 表示每个满足 P 的数之下还有更小的同类。','如果一个数都没有，严格递降的条件也成立。'),
  '空集也满足“每个成员都有更小的同类”。非空条件排除了这个例外。')
 before('s2-6-shrink',t('(n : Nat)',[('k','Nat'),('lt','k < n'),('newRoot','Q.Root k')],'∃ m : Nat, m < n ∧ Q.Root m',('witness',0,pair(1,2)),'证明存在更小的候选分母。','更小和仍是候选缺一不可。','两项条件需要描述同一个数。'),
  '把这个存在命题简记为 Q.Smaller n。严格变小保证递降不会原地踏步。')
 # Progress from a constructor to preservation, then cancellation under a hypothesis.
 change('s2-1-step',1,t('',[('n','Nat'),('m','Nat'),('e','n = m')],'Nat.succ n = Nat.succ m',
  ('subst',2,('refl',('succ',0))),'证明相等的自然数有相等的后继。','两个后继的构造方式相同。','先考虑两个输入相同时的等式。'))
 d=read('s2-1-step');d['tasks'][1]['referenceAnswer']['nodes'][0]['positions']=[1];save(d['id'],d)
 change('s2-1-back',1,t('',[('n','Nat'),('m','Nat'),('e','m = Nat.succ n'),('Nat.pred_succ n','Nat.pred (Nat.succ n) = n','前驱计算')],'Nat.pred m = n',
  ('subst',('symm',2),3),'证明 m 的前驱是 n。','m 是谁的后继？','比较已知计算式和目标，找出需要换名的部分。'))
 change('s2-4-difference',1,t('(a b c : Int)',[('Int.sub_add_cancel a b','a - b + b = a','加回减数'),('e','a - b = c')],'c + b = a',('subst',1,0),'证明差加上减数等于被减数。','c 记录的是哪两个量的差？','给一段算式取名，等式仍然成立。'))
 # Require an universal proof for arbitrary denominators, without repeating the arithmetic lemma.
 d=read('s2-6-shrink');q=d['tasks'][-1]
 q['inputs'][1].update(term='Q.reduceAt',type='∀ n : Nat, Q.Root n → Q.EvenRule → Q.Smaller n')
 q['referenceAnswer']=circuit(bind(bind(app(1,'1','0',0))))
 q['initialBoard']=dict(nodes=q['referenceAnswer']['nodes'][:1],uid=1,pos={},links={'t0.0':'p0'})
 save(d['id'],d)
 # Build a total function to a specification, then specialise it to negation.
 d=read('07-bool');q=d['tasks'][0]
 q['behavior']='branches'
 q['objective']='定义布尔函数。输入 false 时返回第一个给定值，输入 true 时返回第二个。'
 q['hints']=['想象一张只有两行的表。','即使两个结果的类型相同，也要看清每一行对应的输入。']
 save(d['id'],d)
 # Keep the induction's base and the shape of case analysis visible, not their bodies.
 for key,index,wires in [('s2-1-all',0,{'t0.0':'p0'}),('s2-3-order',0,{'t0.0':'p0','p0.0':'p1'})]:
  d=read(key);q=d['tasks'][index]
  q['initialBoard']=dict(nodes=q['referenceAnswer']['nodes'][:len(wires)],uid=len(wires),pos={},links=wires)
  save(key,d)
 # A common sign rule, followed by rewriting inside a product.
 d=read('s2-4-times');q=d['tasks'][0]
 q['context']='(a b c : Int)'
 q['inputs'].append(dict(id='s2',term='h',type='c = -b',role='given'))
 q['outputs'][0]['type']='-a * b = a * c'
 q['objective']='证明左因子取反与右因子换成其相反数得到相同的积。'
 q['referenceAnswer']=circuit(('subst',('symm',2),('trans',1,('symm',0))))
 q['components']['recommended']=['symm','trans','subst']
 q['hints']=['两个乘积中的负号可以放在同一个位置吗？','把 c 读成它表示的那个数，再比较两边。']
 q['introFigure']['caption']=q['example']=q['outputs'][0]['type']
 save(d['id'],d)
 # Exercise explicit intermediate goals without listing the required parts in order.
 hints={
 '01-05':('哪一种类型只在两条规则之间出现？','一个函数的结果也可以成为另一个函数的输入。'),
 '01-06':('A → B → C 读作 A → (B → C)。','第一次应用的结果仍然是一条规则。'),
 '02-03':('要交付的函数应接受什么类型的值？','在函数内部，暂时把这个输入当作手中的已知项。'),
 '02-05':('如果前提成立，哪一条规则就有了用武之地？','试着把前提当作函数的输入，把结论当作输出。'),
 '03-iff':('两个方向的起点分别是什么？','一个方向允许忽略重复的证据，另一个方向允许重复使用证据。'),
 '04-order':('同一类型的两个对象也可能有不同的作用。','对照谓词中的变量，分清哪一个对象先被给出。'),
 '05-symm':('从一个两端相同的等式出发，目标只差几处？','选中代换元件后，可以指定相同符号中哪些位置发生改变。'),
 '05-congr':('两个表达式外层的函数相同。差别在哪里？','一个等式中的输入值，也可以出现在较大的表达式里。'),
 '06-define':('目标是一个能产生新命题的函数。','And 接受的是两个命题。对于同一个对象，两条谓词各给出了什么？'),
 '07-select':('一个函数的类型并没有规定每种输入得到的值。','判断这条规则是不是把两个布尔值原样送回了。'),
 '08-dne':('假设 P 不成立，这跟手中的哪条证据无法共存？','分类讨论的两路都需要交付 P，即使其中一路发生了矛盾。'),
 '09-final':('代表改变后，哪一个中间量保持不变？','后续函数能区分两个相等的输入吗？'),
 's2-2-dist':('想象把一块矩形切成两块。','整块矩形的方向和两小块的先后顺序可以分别考虑。'),
 's2-4-sign':('相反数还能再取一次相反数。','相反数的相反数与原数是什么关系？'),
 's2-5-dense':('中间的数要同时满足哪两个严格不等式？','这两条不等式中的中间量必须是同一个数。'),
 's2-6-sqrt':('一个满足方程的有理数会让哪个集合变成非空？','同一个分母既是自然数，又有对应的候选资格证明。')}
 for k,lines in hints.items():
  d=read(k);d['tasks'][-1]['hints']=list(lines);save(k,d)
 # Make "choose a replacement site" discoverable before it becomes essential.
 d=read('05-subst');d['tasks'][-1]['outro']='相等的对象可以在同一性质中互换。一个对象出现多次时，也可以只换其中一处。选中代换元件后，「替换位置」会列出可选的位置。';save(d['id'],d)
 d=read('s2-6-shrink')
 d['tasks'][0]['intro']='Q.Root n 表示存在自然数 a，使 n > 0 且 a² = 2n²。一个分母能否代表解，与它是不是最小的解，是两个不同的问题。'
 d['tasks'][1]['intro']='若 a = 2k，代入 a² = 2n² 后可得 n² = 2k²。这里的约分与比较引理还保证 0 < k < n。它适用于任意候选分母，但需要平方奇偶律成立。'
 d['encyclopedia']['definition']=d['tasks'][0]['intro']+d['tasks'][1]['intro']
 save(d['id'],d)
 # Refer to names rather than card positions, which are movable on the board.
 d=read('07-bool');q=d['tasks'][0]
 q['objective']='构造布尔函数。输入 false 时返回 a，输入 true 时返回 b。'
 for c in q['additionalCases']:
  for v,name in zip(c['inputs'],['a','b']):v['term']=name
 save(d['id'],d)
 # Intro illustrations should give a familiar example, not repeat the target.
 illustrations={
 's2-1-step':('0, 1, 2, 3, …','每个数都有下一格。'),
 's2-1-back':('Nat.pred 0 = 0','在自然数中，向左走到零就停下。'),
 's2-1-all':('P 0　·　P 1　·　P 2　·　…','数列没有末项，论证却可以只有有限步。'),
 's2-2-count':('3 + 0 = 3','从三出发，还没有走动。'),
 's2-2-comm':('3 + 5　·　5 + 3','两组物品可以从不同的一边数起。'),
 's2-2-sub':('2 − 5 = 0','自然数减法在零处截断。'),
 's2-2-dist':('3 × (4 + 2)','同一块地可以分成两块。'),
 's2-3-min':('{4, 7, 10, …}','集合没有最大元，也可能有最小元。'),
 's2-4-sign':('−2, −1, 0, 1, 2','零把数轴分成正负两侧。'),
 's2-4-difference':('3 − 5 = −2','借助负数，差也可以记录方向。'),
 's2-4-times':('3 × (−2)','连续三天，每天支出两元。'),
 's2-5-dense':('1/3　…　1/2','在有理数中，两个不同的数不会紧挨着。'),
 's2-6-strong':('P 0, P 1, …, P (n − 1)','当 n 大于零时，可以使用它之前的所有情形。'),
 's2-6-shrink':('12 > 6 > 3','严格递降的自然数序列终会停下。'),
 's2-6-sqrt':('1² + 1² = 2','勾股定理给出了单位正方形对角线的平方。')}
 for k,(formula,caption) in illustrations.items():
  d=read(k);fig=d['tasks'][0]['introFigure']
  fig['items'][0].update(label=formula,description=d['encyclopedia']['title'])
  fig['caption']=caption
  save(k,d)
