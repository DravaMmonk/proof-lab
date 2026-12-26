# 《证明完毕》关卡配置

每个编号文件都包含一关所需的数据。完整课程按前置依赖计算每关的可用元件与能力。增加关卡时，将相对于 levels/ 的路径（含系列目录）写在所有前置关卡之后。保存进度时使用关卡 id，改顺序不会把其他关的方案移过来。

## 版本 2

每关共用 version、id、series、chapter、title、encyclopedia、tutorial、requires 和 teaches。其余字段放入 tasks 数组，每项代表一段任务。单任务关也使用一个元素的数组。任务按数组顺序解锁。03-04.json 展示了多段任务的写法。

每段任务的 taskId 在本关内唯一且稳定，请使用字母、数字、下划线或连字符。原有任务使用 "1" 以兼容旧存档。任务沿用关卡标题，可分别设置 intro、introPages、introFigure、objective、参考答案及结语。任务之间的方案独立保存。

## 基础教学、练习与星标

- 只有基础教学关必做。给这类关卡填写非空的 `tutorial`，说明第一次教给玩家的操作或基本概念，例如「任取对象与局部作用域」。可以先给好局部接线，让玩家专注于刚学的规则。
- 未填写 `tutorial` 的关卡都能跳过。普通练习至少留出一个需要自己判断的问题，例如怎样选中间式，或怎样在两个目标间共享证据。若只剩一次直接套用，就把它合并到教学中、改写题目或减少预接线。
- ★ 阶段挑战在一关内综合检验已学知识。例如 9-8 仅给出两个起点和跨两格的规则，玩家要自己构造归纳命题。10-15 则要协调等式方向和嵌套表达式中的替换位置。
- ★ 元件拓展指出一个已学元件及其新用法。5-9 需要选择等式中不同的代换位置。54-1 从一次实例检验出发，用乘法性说明整类输入的性质。
- 两类星标都属于选做关。在 `dist/course/advanced.js` 中按稳定关卡 id 登记，写清关键判断。章节位置、定理名气和元件数量都不能单独决定星标。普通练习不标星。

检查难度时，分别尝试只用必学元件和带上已获奖励两种解法。可以保留简短的热身任务。例如在 3-12 中，做过 2-8 的玩家可以用一次函数复合完成第一题。第二题要求从同一假设分别推出两个结论，并识别它们不能同时成立。玩家仍能用自己做出的元件节省步骤，同时有机会练习新的推理。

## 依赖与能力

`index.json` 决定教学顺序。点「下一关」按顺序经过可进入的星标关。遇到连续的选做关时，可以在跳过确认框中直达下一节基础教学。

关卡编号随排序变化，存档和证明引用使用稳定 id。题意或端口含义变化时使用新的 `taskId`，将旧端口登记在 `dist/course/replaced-tasks.js` 供玩家导出。给已通关的关卡追加练习时，从第一道未完成的题继续。已核验的个人成果仍可使用，新增练习要单独完成。

`requires` 只列直接前置关卡的稳定 id。首关使用空数组。省略时只依赖最近的基础教学。基础教学只能依赖基础教学。后续题需要已提交的证明或自制元件时，列出该成果的来源，省去能从其他依赖继承的关卡。避免把相邻顺序写成硬性要求。新开放的能力由 `teaches` 沿这些依赖传递。

`optional` 由编译器根据 `tutorial` 计算。跳过保留当前方案和已完成任务，不授予通关、证明或元件。若某一元件只是另一种解法，基础答案和开局不依赖它，另写 `alternativeAnswer`。玩家亲手做出元件后，托盘才会为这条解法推荐它。单独解锁关卡不会生成元件。

* Chapter 1 consists of four wire-only matching levels. The functions chapter introduces application and named slots before abstractions and local variables. A final challenge uses both.
* The backward feature starts at the nested conjunction. Disjunction teaches shared metavariables. An inferred requirement never supplies evidence.
* Arbitrary objects are introduced with scope. A binder pN exposes lN only inside its body pN.0. In nested quantifiers a later binder must never capture an earlier argument.
* For merged single-task levels, formerLevel preserves the previous save, notebook and completion key. Reordering a chapter or changing task position must not change these keys.

## 画布上的数学语言

抽象与应用各用一个元件。接线确定类型后，bind 在函数、蕴含和全称目标下分别显示函数抽象、假设和任取。app 在使用条件句或已知的全称命题时分别显示应用条件和代入特例。显示名称不改变元件标识、接线或验证要求。

等量代换元件 subst 支持可选的 positions 字段。省略时按接线推断。指定时，使用从 0 起算的非空位置数组，按原证明中匹配子项的阅读顺序编号。例如 x = x 沿 x = y 代换，[0] 得到 y = x，[1] 得到 x = y。所有案例使用同一组位置，结果仍须符合下游端口。暂不在量词内部做代换。

## Player-built parts

Design a sequence of puzzles around one reusable result. First give the player a reason to build it. Then use it in a different context where the player can see the benefit of the abstraction. Keep an inspectable path back to the actual solution. For example, `07-select` produces negation, `07-twice` cites both of its equations to prove involution, and `07-toggle` reuses that theorem for an arbitrary pricing function.

* Reserve `components.unlock` for language rules, constructors, eliminators, explicitly named principles and the instance checker in `primitives`. A given assumption or external lemma belongs to its exercise.
* Put `"creates": "mulNat"` on the exact task that establishes the part's interface. Each part has a single producer. Define its signature, contract, rendering, computation or inference and Lean interpretation together. The public contract must be established on abstract inputs or a closed value. Concrete tests alone cannot certify a general rule. Scope-limited tasks and open subgoals cannot create unrestricted parts.
* Finish the producing level before placing a part in an eligible later level. Within one level, a later task can already cite a submitted result. A constant such as `q_s2_6_prefix_1_0_0 P` identifies a declaration by level, task, zero-based case and goal. Use only a preceding task in the same level or a prerequisite. The compiler records every citation, including a calculation law such as `q_07_select_1_0_0_law1`.
* Leave unencapsulated solutions in the notebook. Reusing a sketch copies only the internal wires and binders. The player must connect new inputs and goals and reselect substitution positions.
* Preserve the source task's stable ID and the distinction between a checked submission and a draft. If evidence is missing, keep old route access and point the player back to the source. Developer reference circuits are labeled previews and grant no personal part.
* Run `node --test tests/library.mjs` to exercise both routes, the producing interfaces, dependency checks and recovery. Regenerate the Lean reports and downloadable archives as described in the README.

## 子目标练习

The assessment field defaults to proof for a complete term of any task kind. subgoals 用于全称目标的局部上下文练习，每个目标需要对应的抽象、类型正确的局部声明和仍待证明的函数体。子目标练习通过仅代表已正确展开目标。4-3 只保留完整证明任务（taskId 为 1），以展开后的状态开局。

## Comparing answers

Set presentation.compareTerms to true for independent matching goals or a single proof goal. Supply referenceAnswer and alternativeAnswer with different terms at every goal in every case. The summary compares each submitted term with a different verified example. Grading still accepts any valid solution.

## 字段说明

| 字段 | 含义 |
| --- | --- |
| version、id、chapter | 配置版本、唯一标识和章节。文件名使用 id 加 .json |
| behavior | Required for definitions and non-matching constructions. Declare the computation in dist/core/computation.js and the corresponding Lean equation in tools/verification/lean-source.mjs. |
| creates | Optional part ID produced by this task. Its interface is checked in dist/core/creations.js. |
| taskKind | Required per task. Use construction for values and type matching, definition for functions with specified behavior, and proof for propositions. Classify by the final goal, including when a function is an intermediate argument. |
| title、intro、objective | 关卡题名、可选的任务前言和一句话任务目标 |
| series | 百科所属系列，包含 id 和 title。系列下按 chapter 分章 |
| introPages | 可选的知识讲解页，每页由 title、icon、formula、caption、body 构成。读完后显示 intro 和配图 |
| introFigure | 前言插图，items 给出图标、标签和说明，links 为图间符号，caption 为图注 |
| encyclopedia | 独立百科词条，包含 title、formula 和 definition |
| example | 知识示例或图注 |
| context | 生成 Lean 示例所需的外围变量声明 |
| inputs | 按端口顺序给出 term、type 和 role。constant 是常量，given 是已知变量或假设，local 仅用于兼容旧配置 |
| outputs | 目标类型。一个关卡可以有多个目标 |
| sample | Optional numeric construction case with constant inputs, a label and one expected natural per output. Set argument for an intermediate Nat → Nat output. The browser and Lean both check the specified result. |
| additionalCases | 使用同一份接线验证的其他案例。输入、输出个数应与主案例相同 |
| components | 决定本关可用元件和玩家操作权限 |
| referenceAnswer | 参考答案，与 initialBoard 结构相同，须用同一套接线通过全部案例 |
| initialBoard | 初始元件、连线、位置和下一个元件的编号 |
| presentation | 控制题面图示、接线方式说明、初始布局和关联百科词条 |
| hints | 从浅到深的提示列表 |
| outro | 可选的知识总结、拓展或百科阅读建议 |

### Merging levels

When moving a single-task level into another level, set the moved task’s `formerLevel` to its old level ID and give it a unique `taskId` within the new level. The old ID remains its save key. Keep its prerequisites available before the merged level.

### Term display

Set `presentation.showTerms` to `true` when the task distinguishes concrete objects or functions. Given cards and component ports then show the term and its type. For construction targets, set `outputs[].term` to the name of the requested object, such as `iterate f a`, in each case. Proof targets show the proposition itself. Omit the flag for type-only tasks. These fields affect presentation only and never supply a proof or a solution.

## 元件和连线

unlock 列出本任务开始引入的语言规则、构造器与消去器。同一关后续任务引入的元件不会向前开放。本关及其前置依赖提供基础解法所需的元件。玩家在更早的选做关中取得的成果可用于其他解法，仍须遵守本关的元件限制。recommended 只决定快捷托盘的内容和顺序。函数抽象统一使用 bind。接线确定输入类型后，画布显示对应的局部变量。

特殊关卡可选填 only（仅允许的元件数组）、disabled（禁用的元件数组）、canAdd 和 canDelete（默认均为 true）。限制会显示在任务和全部元件列表中。only 和 disabled 使用元件类别名，如 bind。普通关卡无需声明限制。

| 元件标识 | 操作 |
| --- | --- |
| app | 函数应用，先接函数，再接参数 |
| bind | 通用函数抽象。pN 对应的局部变量为 lN |
| pair、split | 合并条件、合取消去。消去时先接合取，再接二元处理规则，输出规则的结论 |
| left、right、andSwap | 取左、取右、交换合取 |
| inl、inr | 补充右支、补充左支 |
| refl、subst | 等式构造器、等量代换。代换先接等式，再接原证明 |
| symm、trans、congr | 对称性、传递性、函数保等。函数保等先接函数再接等式 |
| witness | 给出见证，先接见证，再接证据 |
| unpack | 使用见证 |
| absurd | 爆炸定理 |
| dne | 双重否定律 |

输入从 s0 开始编号，目标从 t0 开始编号，元件从 p0 开始编号。initialBoard.links 以目标端口为键，来源为值。例如第一关 t1.0 对应 s0，表示第一个项已经接到第二个目标。initialBoard.pos 可分别存放 desk 和 phone 两套坐标。没有坐标的元件由工作台自动安排。

开启开发者模式后，在游戏设置或方案菜单中选择「导出本关配置」，即可获取同一份独立文件。玩家的「导出电路」保存个人解法，格式与关卡配置不同。

introHeading 是可选的前言小标题。前言和配图讲解概念，可用独立例子。objective 只描述目标，覆盖所有案例。解题步骤放在 hints 中。

Player grading uses assessTask. Constructions run the same circuit on at least two cases. Matching uses the declared types. Other constructions check the resulting values, including functions passed as arguments. Definitions apply the submitted function to fresh arguments, both Boolean branches or symbolic recurrence equations in each configured context. Proofs check the displayed proposition and its scope. Extra proof cases exercise the reference answer only. Every reference must pass all cases.

## 数学基础后半程

- Use either and absurd to eliminate disjunction and falsehood. Unpack introduces a local witness. Earlier proofs unlock contra and dne.
- choose、recur 与 induction 分别处理布尔分支、自然数递归与归纳证明。em 引入经典排中律。08-equivalence 的构造性任务禁用 em、dne。
- Use behavior to check computation after type checking. The flip rule checks both Boolean inputs. The rec and iterate rules check the initial value and the symbolic successor step.
- 这些检查针对随附任务的参数与表达式片段，不充当通用 Lean 验证器。新增题型时需同时补充判定与反例测试。

## 系列二与 Lean 核验

系列二使用 s2- 开头的稳定关卡编号。配置中的 chapter.id 在系列内计数，地图和关卡号按课程顺序跨系列连续编号。比如数学基础共 8 章，算术的第一个章节显示为第 9 章，第一关为 9-1。带 label 的输入在画布上显示简称，term 保留 Lean 声明。角色为 constant 的规则及前置结论在核验时必须能够从标准库、配套证明或更早声明构造。addNat 检查加法递归，bits 检查二进制位数递归。算术的两条路线在平方奇偶性一关汇合。

The success dialog links to the current reference and the developer settings provide the whole report. Download the replay kit for both pinned Lean workspaces. The project root supplies `References.lean`. Set `proofWorkspace` to `frontier` on a level that needs the other project. Its declarations are generated in `Frontier.lean`. Only refer to earlier declarations in the same workspace. Names encode the level, task, zero-based case and goal. The law suffix adds computation specifications.

## Teaching through the board

- Vary one condition at a time. In `02-nested`, either projection is a proof of P → P → P. Reusing the first projection for a function returning its second input fails on 2 and 5. Model that difference with an actual computation rule.
- Keep witness selection, scope, necessary hypotheses and rewrite positions in the player's hands. A long exercise may start with the already-practiced half of the argument. Check that its initial board still leaves a decision to make.
- Use `scope: "reduction"` when the player constructs a proof transformation. Name what must still be supplied to obtain the conclusion. Use a separate conditional scope for results with outstanding premises.

## Mathematical examples

- Use `presentation.symbols` to keep the variables of the problem and map complete Lean identifiers to readable mathematical symbols. Proof generation always uses the original statements. Supply a short label for each premise or library result.
- For a testable constant, `trial` contains a proposition in `type`, a Lean proof in `term` and an explanation in `detail`. Include a reason why a tempting choice fails. Probe results are usable evidence, including negations. An exercise with several valid witnesses must accept every valid proof.
- Leave hypotheses in the context or use the given role. Constants must be justified in Lean. Make clear which theorem was provided and what the player actually derived.
- For a task deriving a result from outstanding mathematical premises, set `scope` to `conditional` and provide each premise as a labeled input with role `given`. The mission and summary must identify the scope. The verification report lists the parameters of the implication.

## Axiom review

Use `assessment: "noChoice"` on a proof task to require a complete term without Classical.choice. Every constant in every case must list its Lean `axioms`, including an empty list for constructive cards. The offline verifier compares those lists against each declaration and checks the final reference independently. Trial cards are excluded. The player can inspect the dependencies of both active and unused inputs. Only connected dependencies, including classical rules below binders, affect the exercise result.
