"""Build both series and the complete portable configuration archive."""
from foundations import b,a,pair,el,no,circuit,ids,prev,refutation,scaffold
from bundle import read,save,publish
names=['','自然数','算术运算','序关系','整数','有理数','高级归纳']
def sym(x):return ('symm',x)
def tr(x,y):return ('trans',x,y)
def call(f,*xs):
 for x in xs:f=a(f,x)
 return f
def le(x,y):return ('leChain',x,y)
def both(x,y):return ('leAnti',x,y)
def S(x):return ('succ',x)
def r(x):return ('refl',x)
def left(h):return ('left',h)
def right(h):return ('right',h)
def t(ctx,ins,goal,expr,objective,h1,h2,unlock='',start=0):
 inputs=[]
 for i,item in enumerate(ins):
  n,ty,*label=item
  inputs.append(dict(id='s'+str(i),term=n,type=ty,role='constant' if label else 'given',**({'label':label[0]} if label else {})))
 ref=circuit(expr)
 init=dict(nodes=ref['nodes'][:start],links={},uid=start,pos={})
 return dict(context=ctx,inputs=inputs,outputs=[dict(id='t0',type=goal)],additionalCases=[],components=dict(unlock=unlock.split(),recommended=list(dict.fromkeys(n['kind'] for n in ref['nodes']))),initialBoard=init,referenceAnswer=ref,objective=objective,hints=[h1,h2],presentation=dict(mode='proof',layout='auto'))
def L(key,title,concept,intro,end,*tasks,opt=False,req=None):
 global prev
 c=int(key[0]);k='s2-'+key
 for i,q in enumerate(tasks):
  q.update(taskId=str(i+1),introHeading=concept,intro=intro if i==0 else '',example=q['outputs'][0]['type'],outro=end if i==len(tasks)-1 else '',introFigure=dict(items=[dict(icon='type',label=concept,description=names[c])],links=[],caption=q['outputs'][0]['type']))
  if key=='2-count':q['example']='add a n = a + n'
  if key=='6-fix' and i==0:q['introFigure']['caption']=q['example']='bits 0 = 0　·　n > 0 时，bits n = bits (n / 2) + 1'
 d=dict(version=2,id=k,series=dict(id=2,title='算术'),chapter=dict(id=c,title=names[c]),title=title,encyclopedia=dict(title=concept,formula=tasks[-1]['example'],definition=intro+' '+end),tasks=tasks,requires=[req or prev],teaches=[])
 if opt:d['optional']=True
 else:prev=k
 ids.append(k);save(k,d)
N='(a b : Nat)'; M='(a b c : Nat)';I='(a b : Int)';Q='(a b : Rat)'
L('1-step','下一格','零与后继','把数轴向右延长一格，得到一个新数。自然数只有两种来历，零，或某个自然数的后继。','构造器决定数据的形状。任何有限次取后继都不会回到零。',
 t('',[('n','Nat')],'Nat.succ n = Nat.succ n',r(S(0)),'证明后继与自身相等。','等式的两端是同一个项。','先构造后继，再考虑自反性。','succ'),
 t('',[('n','Nat')],'Nat.succ (Nat.succ n) = Nat.succ (Nat.succ n)',r(S(S(0))),'证明二次后继的自反性。','括号中也是自然数。','同一个构造器可以多次出现。'))
L('1-back','回到原处','前驱与后继','自然数轴有左端点。Nat.pred 取前驱，在零处停留。','前驱是后继的左逆。交换复合的顺序，在零处就会出错。',
 t('',[('n','Nat'),('Nat.pred_succ n','Nat.pred (Nat.succ n) = n','前驱计算')],'n = Nat.pred (Nat.succ n)',sym(1),'证明来回一步保持原值。','比较等式方向。','交换计算规则的两端。','predNat'),
 t('',[('n','Nat')],'Nat.pred n = Nat.pred n',r(('predNat',0)),'证明前驱与自身相等。','留意最外层符号。','前驱也是一个项。'))
L('1-zero','左端点','构造器互斥','若把零也当作后继，自然数的起点就消失了。Peano 公理把两种形状分开。','矛盾来自两个构造器互斥，与具体的 n 无关。',
 t('(n : Nat)',[('Nat.succ_ne_zero n','Nat.succ n = 0 → False','后继非零')],'0 = Nat.succ n → False',b(a(0,sym('0'))),'证明零不是任何数的后继。','哪个假设会导致矛盾？','假设等式成立，检查它的方向。'))
L('1-inj','同一落点','后继的单射性','沿着数轴向右移动一步，原来的距离不会消失。','能从相等的输出恢复相等的输入，是单射性的刻画。',
 t(N,[('h','Nat.succ a = Nat.succ b'),('Nat.pred','Nat → Nat','前驱函数'),('Nat.pred_succ a','Nat.pred (Nat.succ a) = a','左端计算'),('Nat.pred_succ b','Nat.pred (Nat.succ b) = b','右端计算')],'a = b',tr(sym(2),tr(('congr',1,0),3)),'证明两个起点相等。','两条计算规则之间缺少一座桥。','让同一个函数作用于已知等式两端，再拼接等式。'))
L('1-recur','计数器','递归的计算规则','递归函数在零给出初值，在后继处使用上一次的结果。两条计算规则会在不同输入上生效。','一个定义给出无限多次计算的共同规则。用归纳可以证明这些结果的共同性质。',
 t('(n : Nat)',[('Nat.succ_eq_add_one n','Nat.succ n = n + 1','后继记法'),('Nat.add_one n','n + 1 = Nat.succ n','加一计算'),('Nat.pred_succ n','Nat.pred (Nat.succ n) = n','前驱计算'),('Nat.pred','Nat → Nat','前驱函数')],'Nat.pred (n + 1) = n',tr(('congr',3,1),2),'证明计数一次再回退得到原数。','先把加一和后继联系起来。','在等式两端取前驱。'))
L('1-all','永远不落后','归纳不变量','两台计数器同步推进。一个关于它们的性质若能沿每一步保持，就能从有限的论证得到无限多个结论。','归纳步骤可以由几条较短的规则组成，辅助性质不必写入最终结论。',
 t('(P Q : Nat → Prop)',[('base','P 0'),('first','∀ n : Nat, P n → Q n'),('last','∀ n : Nat, Q n → P (Nat.succ n)')],'∀ n : Nat, P n',('induction',0,b(b(a(a(2,'1'),a(a(1,'1'),'0'))))),'证明 P 在每个自然数上成立。','中间性质 Q 出现在哪两条规则里？','归纳步骤有一个自然数和一份当前证据。',start=1))
L('1-gap','跳两格','二步归纳','每次走两格会把数轴分成奇偶两条路线。相邻两格合成的状态可以每次前进一步。','改变归纳命题，往往能把特别的步长化成普通归纳。',
 t('(P : Nat → Prop) (n : Nat)',[('h','P n ∧ P (Nat.succ n)'),('jump','P n → P (Nat.succ (Nat.succ n))')],'P (Nat.succ n) ∧ P (Nat.succ (Nat.succ n))',pair(right(0),a(1,left(0))),'证明相邻两格的性质能向前移动一格。','相邻窗口有一格重叠。','新窗口的末项来自旧窗口的首项。'),opt=True)
add=t('',[('a','Nat')],'Nat → Nat',('recur',0,b(b(S('0')))),'从 a 开始向前走 n 步，定义加法函数，使 add a n = a + n。','增加一次输入，需要怎样改变上次的结果？','递归初值是 a，递推收到索引和先前的结果。只给后者取后继。')
add['behavior']='addNat'
add['outputs'][0]['term']='add a'
L('2-count','把步数加起来','递归定义加法','从位置 a 出发，每前进一步就取一次后继。走零步时仍在起点。','加法的两条计算规则是 a + 0 = a 和 a + (n + 1) = (a + n) + 1。',add)
L('2-add','零在哪边','加法的递归方向','自然数加法可以对第二个参数递归。右边的零直接参与计算，左边的零则需要一般性论证。','同一个单位元，在定义的两侧可能有不同的证明难度。',
 t('(n : Nat)',[('Nat.zero_add n','0 + n = n','左零律'),('Nat.add_zero n','n + 0 = n','递归初值')],'0 + n = n + 0',tr(0,sym(1)),'证明零在两侧得到同一结果。','两式有共同的终点。','将第二条等式反向。'))
L('2-comm','谁先出发','加法交换律','交换两个加数，和保持不变。归纳时，需要比较两个加数分别取后继时的结果。','这一步配合零的情形，可将交换律推广到任意自然数。',
 t(N,[('ih','a + b = b + a'),('Nat.succ','Nat → Nat','后继函数'),('Nat.add_succ a b','a + Nat.succ b = Nat.succ (a + b)','右递归'),('Nat.succ_add b a','Nat.succ b + a = Nat.succ (b + a)','左后继')],'a + Nat.succ b = Nat.succ b + a',tr(2,tr(('congr',1,0),sym(3))),'证明交换律的后继情形。','两边各有一个新出现的后继。','在归纳假设两端施加后继函数。'))
L('2-total','从一步到全部','交换律的归纳证明','Q.Step a 是上一关得到的归纳步骤，适用于任意第二个加数。Q.sumInd 表示对这个加数做自然数归纳。','刚刚证明的交换律可以当作后续关卡的规则。归纳假设只在归纳步骤内有效。',
 t('(a : Nat)',[('q_s2_2_add_1_0_0 a','0 + a = a + 0','已证零的情形'),('q_s2_2_comm_1_0_0 a','Q.Step a','已证归纳步骤'),('Q.sumInd a','a + 0 = 0 + a → Q.Step a → ∀ b : Nat, a + b = b + a','加法归纳')],'∀ b : Nat, a + b = b + a',call(2,sym(0),1),'证明交换律对任意第二个加数成立。','归纳起点与归纳步骤的方向需要一致。','比对零的情形中两个加数的位置。'))
L('2-assoc','三项相加','加法结合律','括号决定先合并哪两段。结合律只改变分组，交换律才改变顺序。','合用两条规律，可以在保留公共前缀的同时重排后面的项。',
 t(M,[('Nat.add_assoc a b c','a + b + c = a + (b + c)','结合律'),('q_s2_2_total_1_0_0 b c','b + c = c + b','交换律')],'a + b + c = a + (c + b)',('subst',1,0),'证明保留首段时后两段可互换。','先用结合律把后两个加数分到同一组。','只有结合律右端含有连续的 b + c，可以在这里代换。'))
def equalityTool(op,kind,word,tip):
 q=t('(A : Type) ['+('Add' if op=='+' else 'Mul')+' A] (a b c d : A)',[('h','a = b'),('k','c = d'),('a '+op+' c','A','起始'+word)],'a '+op+' c = b '+op+' d',('subst',1,('subst',0,r(2))),'证明对应的两项分别相等时，'+word+'也相等。','起点和终点之间，可以只变动一个位置。',tip)
 q['referenceAnswer']['nodes'][1]['positions']=[1]
 q['hints'].insert(1,'从一个两端相同的等式出发，保留左边。代换元件可以选择替换位置。')
 L('2-'+kind,'不变的'+word,word+'的保等性','A 代表一种允许用 '+op+' 运算的类型。即使不知道运算的具体算法，等式仍然约束着结果。','证明只涉及相等的输入，无须交换律或结合律。因而这条结论也适用于整数和有理数。',q,opt=True)
 d=read('s2-2-'+kind);d['proves']=[kind];save(d['id'],d)
equalityTool('+','addEq','和','在起始和的自反等式里只改右边的 a，再替换同一侧的 c。')
L('2-cancel','相同的前缀','加法消去律','两个和相等且有相同的加数时，可以消去这个公共加数，得到剩下两项相等。','加法可消去。乘法需要额外留意公共乘数是否为零。',
 t(M,[('h','b + a = a + c'),('q_s2_2_total_1_0_0 a b','a + b = b + a','交换律'),('Nat.add_left_cancel','a + b = a + c → b = c','左消去')],'c = b',sym(a(2,tr(1,0))),'证明 c = b。','公共项出现在不同位置。','先得到 a + b = a + c。'))
L('2-sub','不会低于零','截断减法','自然数中，三减五的结果约定为零。失去的差额解释了为什么加减不能总是互相撤销。','把自然数扩展到整数后，减法才能处处成为加法的逆运算。',
 t(N,[('h','a ≤ b'),('Nat.sub_eq_zero_of_le','a ≤ b → a - b = 0','截断规则'),('Nat.sub_self b','b - b = 0','自身相减')],'a - b = b - b',tr(a(1,0),sym(2)),'证明 a − b = b − b。','两个差是否都等于零？','分别证明两个差等于零。'),
 t(N,[('Nat.add_sub_cancel b a','b + a - a = b','撤销加法'),('Nat.add_sub_cancel a b','a + b - b = a','撤销加法'),('e','a = b')],'b + a - a = a + b - b',tr(0,tr(sym(2),sym(1))),'证明两边的差相等。','这次没有发生截断。','先分别恢复两个起点。'))
L('2-product','把矩形转过来','乘法与单位元','每行放一个点的矩形，旋转后只剩一行。','单位元保持原值，零元把所有输入送到零。',
 t('(a : Nat)',[('Nat.mul_comm 1 a','1 * a = a * 1','乘法交换律'),('Nat.mul_one a','a * 1 = a','右单位元')],'a = 1 * a',sym(tr(0,1)),'证明左乘一保持原值。','比较两个方向的单位元。','把已知的右乘一放在等式链末端。'))
equalityTool('*','mulEq','积','先保留一边的原积，再改变另一边的两个因子。')
L('2-dist','切开的矩形','分配律','一个矩形分成两块，面积既可整体计算，也可分别计算再求和。','递归式 a × (b + 1) 是分配律在一条窄边上的特例。',
 t(M,[('Nat.mul_comm (b+c) a','(b + c) * a = a * (b + c)','旋转矩形'),('Nat.mul_add a b c','a * (b + c) = a * b + a * c','切分'),('Nat.add_comm (a*b) (a*c)','a * b + a * c = a * c + a * b','交换两块')],'a * c + a * b = (b + c) * a',sym(tr(0,tr(1,2))),'证明两块面积之和等于原面积。','观察求和的次序。','找到以 a * (b + c) 为中间项的路线。'))
L('2-pow','再乘一次','乘方','指数记录同一因子重复出现的次数。零次乘积取乘法单位元。','结合律允许把最后两次乘法合并成一次乘平方。',
 t(N,[('Nat.pow_succ a b','a ^ Nat.succ b = a ^ b * a','乘方递推'),('Nat.mul_comm (a^b) a','a ^ b * a = a * a ^ b','乘法交换律')],'a * a ^ b = a ^ Nat.succ b',sym(tr(0,1)),'证明新因子放在最前面也能得到下一次幂。','新因子出现在哪一端？','关注乘法的两个方向。'),
 t(N,[('Nat.pow_succ a (b+1)','a ^ (b + 1 + 1) = a ^ (b + 1) * a','幂的递推'),('Nat.pow_succ a b','a ^ (b + 1) = a ^ b * a','幂的递推'),('Nat.mul_assoc (a^b) a a','a ^ b * a * a = a ^ b * (a * a)','乘法结合律')],'a ^ (b + 1 + 1) = a ^ b * (a * a)',tr(('subst',1,0),2),'证明连续两步等于乘上一个平方。','哪一个幂还能再展开一次？','找出第一条等式右端可以替换的部分，再比较乘法的分组。'))
L('2-frame','同一张图纸','复合表达式与等量代换','一块矩形的长和宽都由两段拼成。两份图纸采用不同的标注，边长却可以逐段比较。','可以在面积表达式里逐个替换，也可以分别证明长宽相等，再合并结论。',
 t('(a b c d x y : Nat)',[('h','a = x'),('k','y = d'),('(a + b) * (c + d)','Nat','原面积'),('b','Nat','b'),('c','Nat','c')],'(a + b) * (c + d) = (x + b) * (c + y)',('subst',sym(1),('subst',0,r(2))),'证明两张图纸的面积相同。','宽度上的标注从哪一端读起？','从原面积的自反等式出发。只改右侧的两个标注。'),opt=True)
L('2-div','零的陷阱','乘法消去的前提','乘以零会抹去全部信息。非零自然数则保留输入之间的区别。','怎样的运算可以被撤销，取决于它是否把不同输入合并了。',
 t(M,[('h','0 < a ∧ a * c = a * b'),('Nat.mul_left_cancel','0 < a → a * b = a * c → b = c','左乘消去')],'b = c',call(1,left(0),sym(right(0))),'证明两个因子相等。','前提包含两种证据。','比较乘积等式的方向。'),opt=True)
L('3-chain','不超过','序的传递性','若 a ≤ b 且 b ≤ c，就能通过共同的中间项 b 推出 a ≤ c。这是序关系的传递性。','传递性允许跳过中间项，但相邻证据的方向和交点必须吻合。',
 t(M,[('h','b ≤ c'),('k','a ≤ b')],'a ≤ c',le(1,0),'证明首项不超过末项。','比较两条关系的共同端点。','传递时让 b 出现在交接处。','leChain'),
 t('(a b c d : Nat)',[('h','a ≤ b ∧ c ≤ d'),('k','b ≤ c')],'a ≤ d',le(left(0),le(1,right(0))),'比较链条的两个端点。','先确认缺少的是哪一段。','合取中的两段分别在首尾。'))
L('3-equal','夹在中间','反对称性','在偏序中，两个元素若互相不大于对方，它们就相等。偏序还具有自反性和传递性。','上界和下界一旦重合，中间的量也随之确定。',
 t(M,[('h','a ≤ b'),('k','b ≤ c'),('l','c ≤ a')],'b = a',both(le(1,2),0),'证明环上的两个量相等。','从 b 出发能否回到 a？','比较 b ≤ a 与 a ≤ b。','leAnti'))
L('3-order','总有先后','全序','自然数可以逐对比较。相等时，两个非严格不等式会同时成立。','全序比偏序多了一项可比较性。在集合包含关系中，这一项通常不成立。',
 t(N,[('Nat.le_total a b','a ≤ b ∨ b ≤ a','可比较性'),('f','a ≤ b → a = b'),('g','b ≤ a → b = a')],'a = b',el(1,b(sym(a(2,'0'))),0),'在给定的两个条件下证明相等。','两种情况应该得到同一结论。','第二个条件给出的等式方向相反。'))
L('3-move','一起向右','加法单调性','平移数轴会改变位置，却保留先后关系。','单调映射把原有的比较变成新的比较。严格单调映射还保留严格不等式。',
 t('(a b c d : Nat)',[('h','a ≤ b'),('k','b ≤ c'),('Q.move d','a ≤ c → d + a ≤ d + c','同加 d')],'d + a ≤ d + c',a(2,le(0,1)),'证明平移后的端点仍有序。','平移前能比较哪两个量？','中间量 b 可以从结论中消去。'))
L('3-strict','不能绕回','严格序','严格小于不允许自身比较。若链条中有一处严格前进，就不可能绕回起点。','严格序的不可自反性是许多终止性证明的起点。',
 t(M,[('h','a ≤ b ∧ b ≤ c'),('Nat.not_le_of_lt','c < a → a ≤ c → False','严格序互斥')],'c < a → False',b(call(1,'0',le(left(0),right(0)))),'排除末项严格小于首项的可能。','什么样的比较与假设冲突？','两段非严格不等式可以合并。'),opt=True)
L('3-min','最小的那一个','良序原理','非空自然数集合一定有最小元。记 Q.Least P 为存在满足 P 的最小数，Q.Falls P 表示每个满足 P 的数都有更小的同类。','良序、强归纳和无穷递降刻画了同一个事实。自然数不能沿严格下降的方向无限走下去。',
 scaffold(t('(P : Nat → Prop)',[('e','∃ n : Nat, P n'),('Q.smaller P','(Q.Least P → False) → Q.Falls P','没有最小元时'),('Q.descent P','Q.Falls P → (∃ n : Nat, P n) → False','递降原理')],'Q.Least P',refutation(call(2,a(1,'0'),0)),'证明非空集合有最小元。','若不存在最小元，集合中的每个数会怎样？','把不存在最小元的假设交给「没有最小元时」，再用递降原理和非空证据导出矛盾。')))
L('4-sign','零的另一侧','整数的构造','Int.ofNat n 表示非负整数。Int.negSucc n 表示负的 n + 1，即 −(n+1)。零只有一种表示。','负整数从 −1 开始计数。用后继偏移一格就避免了负零。',
 t('(n : Nat)',[('Q.sign n','Int.negSucc n = -Int.ofNat (Nat.succ n)','负数构造')],'-Int.ofNat (Nat.succ n) = Int.negSucc n',sym(0),'证明负后继与负数构造器表示同一个整数。','同一个数出现了两种记法。','检查构造等式的方向。'),
 t(I,[('h','-a = -b'),('Int.neg_neg a','Int.neg (-a) = a','左侧双负号'),('Int.neg_neg b','Int.neg (-b) = b','右侧双负号'),('Int.neg','Int → Int','取相反数')],'a = b',tr(sym(1),tr(('congr',3,0),2)),'证明相反数相等的两个整数相等。','取两次相反数会怎样？','在原来的等式两端再取一次相反数。'))
L('4-inverse','相反数之和','加法逆元','每个整数 a 都有加法逆元 −a。它们的和等于零。','零是自己的加法逆元。逆元的存在使整数加法构成群。',
 t('(a : Int)',[('Q.opposite a','a + -a = 0','相反数相抵'),('Int.add_comm (-a) a','-a + a = a + -a','整数交换律')],'-a + a = 0',tr(1,0),'证明 −a + a = 0。','两次变化能否交换？','连接相同的中间和。'))
L('4-difference','同一差额','整数减法','有了负数，a 减 b 可以统一表达为加上 b 的相反数。','整数减法没有截断，扣除再加回在所有整数上都成立。',
 t(I,[('Int.sub_eq_add_neg','a - b = a + -b','减法定义'),('Int.add_comm a (-b)','a + -b = -b + a','交换加数')],'-b + a = a - b',sym(tr(0,1)),'证明 −b + a = a − b。','把减法改写成加上相反数。','比较两式共有的和。'),
 t(I,[('Int.sub_add_cancel a b','a - b + b = a','恢复原数'),('h','a = b')],'b = a - b + b',sym(tr(0,1)),'在给定条件下证明等式。','抵消之后还需要一条等式。','检查起点是 a 还是 b。'))
L('4-times','负号穿过乘积','有符号乘法','负号可以附在因子上，也可以附在整个乘积上。','同一乘积的两个表达式，即使负号位置不同，也可能表示相同的数。',
 t(I,[('Int.mul_neg a b','a * -b = -(a * b)','负号移出'),('Int.neg_mul a b','-a * b = -(a * b)','负号移出')],'-a * b = a * -b',tr(1,sym(0)),'证明负号可以从左因子移到右因子。','哪一种写法能同时连接两个端点？','两条等式拥有相同的右端。'))
L('4-abs','距离没有方向','整数绝对值','Int.natAbs 把整数映射为到原点的自然数距离。方向信息在这里消失。','由绝对值相等不能推出原数相等。距离保留了大小，却没有保留朝向。',
 t(I,[('Q.subFlip a b','b - a = -(a - b)','反向位移'),('Int.natAbs','Int → Nat','绝对值'),('Int.natAbs_neg (a-b)','Int.natAbs (-(a - b)) = Int.natAbs (a - b)','反向等距')],'Int.natAbs (b - a) = Int.natAbs (a - b)',tr(('congr',1,0),2),'证明交换两点不改变距离。','交换端点会改变位移的正负。','对位移等式取绝对值。'))
L('4-square','平方看不见正负','绝对值与乘法','乘积的绝对值等于绝对值的乘积。这个关系把整数中的等式带回自然数。','在有理数的平方问题中，这样可以把带符号的分子换成它的绝对值。',
 t(I,[('h','a * a = b * b'),('Int.natAbs','Int → Nat','绝对值'),('Int.natAbs_mul a a','Int.natAbs (a * a) = Int.natAbs a * Int.natAbs a','左侧乘积'),('Int.natAbs_mul b b','Int.natAbs (b * b) = Int.natAbs b * Int.natAbs b','右侧乘积')],'Int.natAbs a * Int.natAbs a = Int.natAbs b * Int.natAbs b',tr(sym(2),tr(('congr',1,0),3)),'证明两个绝对值的平方相等。','先比较两个平方到零的距离。','注意乘积法则的两个方向。'),opt=True)
L('5-fraction','同一个数','有理数与分数等价','Rat.divInt a b 表示整数之比。分母非零时，两组分数表示是否等价可以通过交叉相乘判断。','有理数把同一个数的多种表示视为相等。Lean 的 Rat 使用规范化表示。',
 t('(a b c d : Int)',[('hb','b ≠ 0'),('hd','d ≠ 0'),('h','c * b = a * d'),('Q.cross a b c d','b ≠ 0 ∧ d ≠ 0 → a * d = c * b → Rat.divInt a b = Rat.divInt c d','分数等价')],'Rat.divInt a b = Rat.divInt c d',call(3,pair(0,1),sym(2)),'证明两个分数表示同一个有理数。','什么条件能保证两个分数都有意义？','分母条件要同时成立，交叉乘积等式要注意方向。'))
L('5-inverse','非零的条件','乘法逆元','有理数 a 的倒数记为 a⁻¹。只有非零的数才有乘法逆元。','乘法交换律把右逆元变成左逆元。零的例外不能用记号约定消除。',
 t('(a : Rat)',[('Rat.mul_inv_cancel a','a ≠ 0 → a * a⁻¹ = 1','右逆元'),('Rat.mul_comm (a⁻¹) a','a⁻¹ * a = a * a⁻¹','交换律')],'a ≠ 0 → a⁻¹ * a = 1',b(tr(1,a(0,'0'))),'证明非零有理数的左逆元律。','为什么结论带有前提？','保留非零假设，把乘法顺序调整到规则需要的方向。'))
L('5-div','除法的含义','有理数除法','有理数除法定义为乘上倒数。逆元律对非零数成立。','一个定义和一个定理有不同的适用范围。a / 0 有约定的结果，不代表 0 有逆元。',
 t('(a : Rat)',[('Rat.div_def a a','a / a = a * a⁻¹','除法定义'),('Rat.mul_comm a (a⁻¹)','a * a⁻¹ = a⁻¹ * a','交换律'),('q_s2_5_inverse_1_0_0 a','a ≠ 0 → a⁻¹ * a = 1','已证左逆元')],'a ≠ 0 → a / a = 1',b(tr(0,tr(1,a(2,'0')))),'证明非零有理数除以自身等于一。','商、积和一之间还有哪种表示？','让倒数出现在左侧，即可复用上一关的结论。'))
L('5-sum','两倍与一半','有理数分配律','同一段长度复制两份，可以记作两倍，也可以写成两段之和。','把两倍展开成和，能把中点问题化成加法比较。',
 t(Q,[('Q.two (a+b)','(a + b) * 2 = a + b + (a + b)','两倍'),('Rat.add_mul a b 2','(a + b) * 2 = a * 2 + b * 2','分配律')],'a * 2 + b * 2 = a + b + (a + b)',tr(sym(1),0),'证明分别翻倍与整体相加等价。','两式有一个共同的起点。','找出整体的两倍。'))
L('5-field','有理数域','域的公理','域把两种运算和相互配合的规律放在一起。Q.AddLaws 与 Q.MulLaws 包含交换、结合与单位元律，前者还含加法逆元。Q.Distrib 表示乘法对加法的分配律。','这里用已有的规范分数运算构造域公理的证明。乘法逆元只要求对非零元素存在，零与一必须不同。',
 t('',[('Q.ratAdd','Q.AddLaws','加法规律'),('Q.ratMul','Q.MulLaws','乘法规律'),('Rat.mul_add','Q.Distrib','分配律'),('Q.pack','Q.AddLaws ∧ (Q.MulLaws ∧ Q.Distrib) → Q.RingLaws','环的定义')],'Q.RingLaws',a(3,pair(0,pair(1,2))),'构造有理数的交换环结构证明。','哪条性质同时涉及两种运算？','注意合取内部的分组。'),
 t('',[('q_s2_5_field_1_0_0','Q.RingLaws','已证环结构'),('q_s2_5_inverse_1_0_0','Q.Inverses','已证左逆元律'),('Q.distinct','(0 : Rat) ≠ 1','非平凡性'),('Q.makeField','Q.RingLaws → Q.Inverses → ((0 : Rat) ≠ 1) → Q.FieldLaws','域的构造')],'Q.FieldLaws',call(3,0,1,2),'构造有理数域的公理证明。','环结构还欠缺哪些要求？','逐个检查域构造器需要的三份证据。'))
L('5-dense','中间还有数','有理数的稠密性','两个不同的有理数在数轴上围出一个区间。mid a b 表示 (a+b)/2。','每次截取更小的区间，都能再次找到有理数。稠密性不保证完备性。',
 t(Q,[('h','a < b'),('Q.ratMoveL a b','a < b → a + a < a + b','左侧平移'),('Q.low a b','a + a < a + b → a < mid a b','比较左端')],'a < mid a b',a(2,a(1,0)),'证明中点严格大于左端点。','比较两个量的两倍。','先得到两个和之间的不等式。'),
 t(Q,[('h','a < b'),('Q.ratMoveR a b','a < b → a + b < b + b','右侧平移'),('Q.high a b','a + b < b + b → mid a b < b','比较右端')],'mid a b < b',a(2,a(1,0)),'证明中点严格小于右端点。','比较两边的两倍。','找出都含 b 的两个和。'),
 t(Q,[('h','a < b'),('mid a b','Rat','中点'),('q_s2_5_dense_1_0_0 a b','a < b → a < mid a b','已证左界'),('q_s2_5_dense_2_0_0 a b','a < b → mid a b < b','已证右界')],'∃ x : Rat, a < x ∧ x < b',('witness',1,pair(a(2,0),a(3,0))),'证明两端之间存在一个有理数。','存在证据需要对象及它满足的全部条件。','两条边界必须讨论同一个对象。'))
L('5-unique','只有一个逆元','逆元唯一性','如果两个候选数都能撤销乘以 a 的效果，它们之间还有差别吗？','这个结论只用到了乘法的结合律和单位元，在更一般的代数系统里同样成立。',
 t('(a b c : Rat)',[('h','b * a = 1'),('k','a * c = 1'),('Rat.mul_one b','b * 1 = b','右单位元'),('Rat.one_mul c','1 * c = c','左单位元'),('Rat.mul_assoc b a c','b * a * c = b * (a * c)','结合律')],'b = c',tr(sym(2),tr(sym(('subst',1,('subst',0,4))),3)),'证明左逆元和右逆元相同。','哪一条等式里同时出现了 b 和 c？','比较两种括号中的乘积，分别找出值为一的部分。'),opt=True)
L('6-strong','整段过去','强归纳法','普通归纳给出前一项的证据。强归纳在第 n 步允许使用所有 m < n 的证据，零处这份条件没有实例。','归纳假设覆盖的范围扩大了，严格小于的要求仍然排除了循环论证。',
 t('(P : Nat → Prop)',[('step','∀ n : Nat, (∀ m : Nat, m < n → P m) → P n')],'∀ n : Nat, P n',('strong',0),'证明性质 P 对所有自然数成立。','归纳步骤能看到几项过去的证据？','这个步骤接收全部较小情形。','strong'),
 t('(P : Nat → Prop) (m n : Nat)',[('hist','∀ j : Nat, j < n → P j'),('m','Nat','较小索引'),('h','m < n')],'P m',call(0,1,2),'从已知范围内取得指定情形的证据。','选择一个索引之后，还有什么条件？','把索引和严格不等式分开交给历史规则。'))
L('6-list','剥去表头','结构归纳','列表由空表和添加表头两种构造得到。Q.ConsStep P 表示对任意表头与表尾，若尾部满足 P，整个列表也满足 P。','结构归纳沿数据的构造方式展开。树的节点有多个子树时，归纳假设也会相应增加。',
 t('(A : Type) (P : List A → Prop)',[('s','Q.ConsStep P'),('e','P []'),('Q.lists P','P [] → Q.ConsStep P → ∀ xs : List A, P xs','列表归纳')],'∀ xs : List A, P xs',call(2,1,0),'证明所有有限列表都具有性质 P。','空表没有可以剥去的表头。','先处理最短的列表，再处理新增表头。'))
L('6-half','折半之后','递归的终止性','计算正整数的二进制位数时，去掉最低位相当于整除二。递归每调用一次，都需要规模严格变小。','零除以二仍是零，不能继续递归。正数条件保证了停机边界。',
 t('(n : Nat)',[('Nat.div_lt_self','0 < n → 1 < 2 → n / 2 < n','整除递降'),('(by decide : 1 < 2)','1 < 2','二大于一')],'0 < n → n / 2 < n',b(call(0,'0',1)),'证明任意正数折半后严格变小。','对于零，这个判断不成立。','整除递降需要被除数和除数各自的条件。'))
L('6-fix','二进制位数','良基递归','Q.Shrinks 表示正数折半后严格变小。Q.bitsBody 在零处返回零，在正数处读取折半后的位数并增加一。Q.run 只允许读取更小输入的结果。','Q.BitSpec 同时规定了零处的值与正数处的递推等式。良基性使这两条等式有了可靠的计算含义。',
 t('',[('q_s2_6_half_1_0_0','Q.Shrinks','已证终止条件'),('Q.bitsBody','Q.Shrinks → Q.Body','递归体'),('Q.run','Q.Body → Nat → Nat','良基递归')],'Nat → Nat',a(2,a(1,0)),'定义二进制位数函数 bits。规定 bits 0 = 0。对正整数 n，要求 bits n = bits (n / 2) + 1，其中 / 表示整除。','递归体对调用条件有什么要求？','把终止证据交给递归体，再封闭递归调用。'),
 t('',[('q_s2_6_fix_1_0_0','Nat → Nat','位数函数'),('Q.bitsOK','Q.Shrinks → Q.BitSpec q_s2_6_fix_1_0_0','递归方程'),('q_s2_6_half_1_0_0','Q.Shrinks','已证终止条件')],'∃ f : Nat → Nat, Q.BitSpec f',('witness',0,a(1,2)),'证明存在符合两条递归方程的函数。','函数本身也能充当存在见证。','函数与规格证明必须针对同一个对象。'))
L('6-parity','平方的奇偶','平方模二','自然数除以二的余数只有零和一。两者平方之后，余数都不改变。Q.mod2 表示取这个余数。','若一个平方是偶数，它的底数也必定是偶数。这是无穷递降中的关键一步。',
 t(N,[('h','a * a = 2 * (b * b)'),('Q.mod2','Nat → Nat','模二'),('Q.modTwo a','Q.mod2 (a * a) = a % 2','平方余数'),('Q.evenDouble b','Q.mod2 (2 * (b * b)) = 0','偶数余数')],'a % 2 = 0',tr(sym(2),tr(('congr',1,0),3)),'证明给定方程中的 a 是偶数。','把原方程放到只有两种余数的世界里。','选取同一个取余函数作用于等式两侧。'))
L('6-shrink','更小的分母','无穷递降','Q.Root n 表示存在自然数 a 使 n > 0 且 a² = 2n²。写 a = 2k 后，约去二得到 n² = 2k²，且 0 < k < n。Q.shrink 封装这段已核验的约分和大小比较。','新的候选分数是 n/k。即使分子分母没有预先约分，递降也会产生矛盾。',
 t('',[('q_s2_6_parity_1_0_0','Q.EvenRule','已证平方奇偶律'),('Q.shrink','Q.EvenRule → ∀ n : Nat, Q.Root n → Q.Smaller n','约分与比较')],'∀ n : Nat, Q.Root n → Q.Smaller n',a(1,0),'证明每个候选分母都对应更小的候选分母。','Q.Smaller n 记录一份更小的见证。','确认约分之前需要知道哪个量是偶数。'))
L('6-min','最小反例','最小元与递降','Q.Falls P 声称每个满足 P 的自然数都能找到更小的同类。良序原理则保证非空时存在最小元。','两种对集合的描述不可能同时成立。这个论证也适用于许多与平方无关的问题。',
 t('',[('q_s2_3_min_1_0_0 Q.Root','(∃ n : Nat, Q.Root n) → Q.Least Q.Root','已证良序原理'),('q_s2_6_shrink_1_0_0','Q.Falls Q.Root','已证严格递降'),('Q.conflict Q.Root','Q.Least Q.Root → Q.Falls Q.Root → False','最小元的定义')],'(∃ n : Nat, Q.Root n) → False',b(call(2,a(0,'0'),1)),'证明不存在候选分母。','非空假设允许你指定一个特殊的分母。','比较最小元和严格递降规则。'))
L('6-sqrt','√2 的无理性','有理数平方的边界','单位正方形的对角线长度满足 x² = 2。Rat 的每个元素都能写成分母为正的规范分数。q.num.natAbs 取分子的绝对值，q.den 取分母。','这里证明了任意有理数 q 都不满足 q² = 2。这正是 √2 的无理性所需的算术结论。正实数平方根的存在性留到实数理论。',
 t('(q : Rat)',[('Q.denPos q','0 < q.den','分母为正'),('Q.clearDen q','q * q = 2 → q.num.natAbs * q.num.natAbs = 2 * (q.den * q.den)','清除分母'),('Q.asRoot q.num.natAbs q.den','0 < q.den → q.num.natAbs * q.num.natAbs = 2 * (q.den * q.den) → Q.Root q.den','候选分母定义')],'q * q = 2 → Q.Root q.den',b(call(2,0,a(1,'0'))),'证明满足方程的有理数拥有候选分母。','分母的正性和平方等式是不同的条件。','从假设得到自然数等式，再核对候选分母定义。'),
 t('(q : Rat)',[('q.den','Nat','分母'),('q_s2_6_sqrt_1_0_0 q','q * q = 2 → Q.Root q.den','已证分母性质'),('q_s2_6_min_1_0_0','(∃ n : Nat, Q.Root n) → False','已证无候选分母')],'q * q = 2 → False',b(a(2,('witness',0,a(1,'0')))),'证明任意有理数的平方都不等于二。','候选分母的存在意味着什么？','具体的分母可以充当存在量词的见证。'))
bits=read('s2-6-fix')
bits['tasks'][0]['behavior']='bits'
bits['tasks'][0]['outputs'][0]['term']='bits'
save('s2-6-fix',bits)
# The integers and order can be explored independently after arithmetic.
for k,reqs in [('4-sign',['2-pow']),('6-strong',['3-min']),('6-parity',['5-dense','6-fix'])]:
 d=read('s2-'+k);d['requires']=['s2-'+v for v in reqs];save('s2-'+k,d)
d=read('s2-2-frame')
d['tasks'][0]['referenceAnswer']['nodes'][2]['positions']=[1]
d['tasks'][0]['alternativeAnswer']=circuit(('mulEq',('addEq',0,r(3)),('addEq',r(4),sym(1))))
save(d['id'],d)
# Trays suggest a family of tools rather than spelling out the proof in execution order.
for key,tools in {
 '03-mirror':'bind app either inl inr',
 '04-carry':'app bind witness unpack',
 '05-places':'refl subst symm pair',
 's2-2-assoc':'subst symm trans',
 's2-2-addEq':'refl subst trans symm',
 's2-2-mulEq':'refl subst trans symm',
 's2-2-pow':'trans subst symm',
 's2-2-frame':'subst refl symm trans',
 's2-5-unique':'symm trans subst refl',
 's2-6-shrink':'bind app witness',
 's2-6-min':'bind app absurd witness',
 's2-6-sqrt':'bind app witness unpack'
}.items():
 d=read(key)
 for task in d['tasks']:task['components']['recommended']=tools.split()
 save(key,d)
from pacing import polish
polish(read,save,t,circuit)
publish(ids)
