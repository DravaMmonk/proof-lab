# 《证明完毕》关卡配置

下载包中每个 JSON 文件包含一关。按 `levels/index.json` 的顺序读取它们，得到本版可玩路线。题库中已退役的关卡不会出现在下载包中。

仓库中，`tools/course/route.mjs` 从 `dist/levels/` 选取已有证明练习，结合 `tools/course/foundations.mjs` 和 `tools/course/arithmetic.mjs` 编排前两个系列。九个系列的主支线、教学重点和先后顺序由 `tools/course/curriculum.mjs` 统一编排。`tools/course/pacing.mjs` 调整关内顺序和预接线，保留题库里的任务编号。运行 `node stamp.mjs` 生成完整的 `dist/generated/course.json`，再运行 `python3 -B tools/content/bundle.py` 重新打包。

## 版本 2

每关共用 version、id、series、chapter、title、encyclopedia、tutorial、requires 和 teaches。其余字段放入 tasks 数组，每项代表一段任务。单任务关也使用一个元素的数组。任务按数组顺序解锁。03-04.json 展示了多段任务的写法。

每段任务的 taskId 在本关内唯一且稳定，请使用字母、数字、下划线或连字符。同一任务跨版本保留稳定编号。任务沿用关卡标题，可分别设置 intro、introPages、introFigure、objective、参考答案及结语。任务之间的方案独立保存。

## 关卡角色与进度

`phase` 指明当前活动。每道题的解法只通过接线表达。

- `learn` 介绍概念或演示操作。预接线可以省去已经掌握的重复步骤，把新知识点对应的选择留给玩家。
- `explore` 让玩家用正例、边界和反例试探规律。例如改变全称和存在量词的次序，设计有一一对应钥匙但没有万能钥匙的一组锁。
- `build` 制作能复用的值、函数或定理。每个新元件都需要后续用途。
- `master` 是可以跳过的独立挑战，在地图上标星。开局没有预放元件或连线，也不预先筛选正确类型的另一端。玩家接好以后仍可读出类型冲突。提示关闭，百科和结论等到整关完成才显示。要求玩家面对新的条件、用途或表示方法。不要只换题目中的字母。
- `practice` 是选做练习。跳过不授予成果。后续系列继续沿用阶段挑战和元件拓展两类星标。星标关都属于支线。

Allocate 30–40% of the tasks in each series to introducing concepts. The four final synthesis levels also belong to the main path.

主线用 `tutorial` 指定本关唯一的新知识点。支线用 `applies` 列出要应用的主线关卡 id。先教新概念，再练习迁移、组合与独立证明。安排同关任务时先做具体实例，再做一般情形，避免在长证明后插入简单的接线练习。

### Branch prerequisites and map placement

In `tools/course/curriculum.mjs`, pass the prerequisite concept IDs after the topic in `main(id, topic, ...requires)`. Start a practice branch with `side(id, ...applies)` and continue it with `follow(id, previous, ...applies)`. Keep at least three distinct practice levels together. A trail may cross a chapter boundary. Keep the main path independent of practice. Use `finale` for the last synthesis and `revisit` for a new puzzle near an earlier one. A return trip has its own stable key and stays optional.

The builder adds the parts and cited results each task needs. It reduces the prerequisites twice, first for proof checking and then with practice order included. The map and directory use the resulting direct `requires`. Where these differ, `proofRequires` lists the direct sources of knowledge for tools, citations and journal replay. A checked first task preserves access after a route change. A draft cannot skip a practice stop.

Assign every level to one topic in `tools/proof-world-layout.mjs`. After changing the level set, adjust the two silhouettes and fixed cells in `tools/arrange-world.mjs`, then run `node tools/arrange-world.mjs` to regenerate `tools/course/atlas-plan.json`. The two cells in each level's `location` give desktop and portrait column and row indices. Every task in that level shares the same region. Unlocks follow checked prerequisites.

After changing a starter circuit, task list or card dimensions, run `node tools/measure-world.mjs` with Playwright CLI available on the path or set `PLAYWRIGHT_CLI` to the executable. Commit the refreshed `tools/course/atlas-boxes.json`. The desktop and phone layouts use unscaled workbench coordinates. Run `node stamp.mjs` and then `node --test tests/world.mjs tests/curriculum.mjs` to check both layouts.

Use `copyOf` on an input to reuse a specific checked construction example. Name the source level and task by stable ID, plus the zero-based goal. Declare it on the corresponding entry in the task's main `inputs` list. The two tasks must have the same number of examples in matching order. Keep the term and type identical to the corresponding checked output in every example. The library rechecks the producer on journal replay. A checked closed theorem can supply a premise directly. A rule that needs arguments retains its own sockets.

## 验收条件

`tools/course/author.mjs` 把作者写的表达式转换为普通接线。字符串指向输入，数组的首项表示元件，函数引入一个局部变量。复用同一个数组会从同一输出分线。普通任务的快捷托盘从当前任务的参考线路提取元件种类，去重后按元件目录排序。取左与取右成对展示，补充左支与补充右支也成对展示。备选解法不改变快捷托盘。全部元件仍由解锁和题目限制决定。新增元件时，在 `dist/ui/part-catalog.js` 中指定唯一的展示专题，其他用途通过检索别名补充。

`workshop` 描述对提交线路的数学要求。一般证明题沿用局部变量、全称代入、等量代换等推理规则。`behavior` 继续支持原有的定义练习。

- 对多目标任务，`$0` 和 `$1` 表示玩家交出的前两项。每条 `rules` 都要成立。可以要求两个输出不同、一个量满足多个不等式、两种构造有相同像等。允许所有满足条件且能被判题器验证的解。
- 布尔值、命题真值及有限函数按真值表枚举。任意数值用精确的有理式、符号和大小关系验证。`models` 必须覆盖全体允许的输入。比如 `b = x + d` 且 `d > 0` 遍历所有有序开区间。三个自然数的排序题还要覆盖含相等在内的 13 种情况。符号比较未确定时拒绝通过。
- `recurrence` 检查初值和任意一步。列表递归检查空表、任意表头和任意尾表结果。向前递归验证查询严格减小，并检查任意历史函数下的结果。观察表只展示有限次试运行。
- `creates` 所得元件必须符合固定的类型和数学规格。定义见 `dist/core/workshop/operators.js` 和 `contracts.js`。题目本身不能降低可复用元件的验收要求。检查器处理的表达式范围有限。新增任务时必须同时提供参考线路、数学规格与 Lean 核验。
- 通用定理的对象参数可以直接作为元件输入。留给玩家决定实例化的对象。其余条件需要再接证明。将以前的结论用作前提时，`term` 引用原声明。不要给出恰好等于目标的专用实例。

## 依赖与存档

`requires` 列出直接前置关的稳定 id，`teaches` 沿依赖传递能力。主线无需选做奖励。`components.unlock` 只用于基础规则。自制元件等整关完成才可使用，同关较早的提交可以作为后续任务的具名前提。

本次重构使用独立档案 `qed.profiles.v2`。游戏不会迁移或擦除旧档案。玩家档案与开发者演示分开保存。载入时按依赖重放笔记本里的通过线路，草稿与完成标记都不能单独授予元件。重交一个改变后续结果的定义时，受影响的进度重新检验，保留原有线路。

## 画布上的数学语言

题目把 `P → False` 简写成 `¬P`，把 `(P → Q) ∧ (Q → P)` 简写成 `P ↔ Q`。配置和证明内核保留展开式。两个蕴含必须恰好互为逆向，`(P → Q) ∧ (Q → R)` 仍是普通合取。点按端口可查看简写的含义。引入等价的关卡 `lab-iff-directions` 先要求玩家根据手中的证据选用一个方向，再把两组等价的正向和反向证明分别接起来，得到「等价传递」。`pIff` 接收两个命题并写出等价命题，证明该命题仍需要两个方向的证据。

抽象与应用各用一个元件。接线确定类型后，bind 在函数、蕴含和全称目标下分别显示函数抽象、假设和任取。app 在使用条件句或已知的全称命题时分别显示应用条件和代入特例。显示名称不改变元件标识、接线或验证要求。

等量代换元件 subst 支持可选的 positions 字段。省略时按接线推断。指定时，使用从 0 起算的非空位置数组，按原证明中匹配子项的阅读顺序编号。例如 x = x 沿 x = y 代换，[0] 得到 y = x，[1] 得到 x = y。所有案例使用同一组位置，结果仍须符合下游端口。暂不在量词内部做代换。

### 可复用的规则

- 在 `creates` 中记录主成果。在 `consequences` 中列出由同一份证明或定义得到的其他规则。每条规则须能追溯到产生它的任务，只有该任务的验收条件已经覆盖的结论才能随之获得。
- 玩家在没有额外前提时也能使用自己做出的 `pTrue` 写出永真命题。它输出的是命题。需要提交该命题成立的证据时，使用「恒真证明」`truthIntro`。
- 编排关卡时，`tools/course/rules.mjs` 将题库中固定的定理整理为本题可调用的规则。题设中的变量、临时假设、待检验的候选和作为数据的对象保留在画布上。只在当前题成立的规则放入 `components.laws`，不写入永久元件库。处理端口和签名时传入当前任务，避免把本题规则带到另一道题。
- 参考解优先复用前面已经验收的成果，再用基础元件补齐推理。快捷托盘按参考线路选取元件，再按目录顺序排列，取左与取右、补充左支与补充右支各自成对。未指定元件清单时，玩家仍可从「全部元件」中选择其他元件。

## Player-built parts

Design a sequence of puzzles around one reusable result. First give the player a reason to build it. Then use it in a different context where the player can see the benefit of the abstraction. Keep an inspectable path back to the actual solution. For example, `07-select` produces negation, `lab-switch-proof` cites both of its equations to prove involution, and `07-toggle` reuses that theorem for an arbitrary pricing function.

* Reserve `components.unlock` for language rules, constructors, eliminators, explicitly named principles and the instance checker in `primitives`. A given assumption or external lemma belongs to its exercise.
* Put `"creates": "mulNat"` on the exact task that establishes the part's interface. Each part has a single producer. Define its signature, contract, rendering, computation or inference and Lean interpretation together. The public contract must be established on abstract inputs or a closed value. Concrete tests alone cannot certify a general rule. Scope-limited tasks and open subgoals cannot create unrestricted parts.
* Finish the producing level before placing a part in an eligible later level. Within one level, a later task can already cite a submitted result. A constant such as `q_s2_6_prefix_1_0_0 P` identifies a declaration by level, task, zero-based case and goal. Use only a preceding task in the same level or a prerequisite. The compiler records every citation, including a calculation law such as `q_07_select_1_0_0_law1`.
* A task-specific citation with no remaining arguments becomes a result input. The builder appends it after ordinary premises to preserve all previous input IDs. Rules with open arguments keep their sockets. Both forms require checked upstream work. The map can show a supplied input even if a particular proof leaves it unused. The proof audit follows only the inputs it uses.
* Leave unencapsulated solutions in the notebook. Reusing a sketch copies only the internal wires and binders. The player must connect new inputs and goals and reselect substitution positions.
* Preserve the source task's stable ID and the distinction between a checked submission and a draft. If evidence is missing, replay the journal and point the player back to the first unavailable source. Developer reference circuits are labeled previews and grant no personal part.
* Run `node --test tests/library.mjs tests/workshop.mjs` to exercise both routes, the producing interfaces, dependency checks and recovery. Regenerate the Lean reports and downloadable archives as described in the README.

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
| consequences | 由同一份提交同时证明的其他规则，由路线编译器关联到各自的声明。 |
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

When moving a single-task level into another level, set the moved task’s `formerLevel` to its old level ID and give it a unique `taskId` within the new level. The old ID remains its save key. Keep its prerequisites available before the merged level. When splitting a multi-task lesson, keep the complete old save key (for example `lab-memory@2`) in `formerLevel`. This preserves the draft, submitted solution and cursor across a move.

### Term display

Set `presentation.showTerms` to `true` when the task distinguishes concrete objects or functions. Given cards and component ports then show the term and its type. For construction targets, set `outputs[].term` to the name of the requested object, such as `iterate f a`, in each case. Proof targets show the proposition itself. Omit the flag for type-only tasks. These fields affect presentation only and never supply a proof or a solution.

## 元件和连线

unlock 列出本任务开始引入的语言规则、构造器与消去器。同一关后续任务引入的元件不会向前开放。本关及其前置依赖提供基础解法所需的元件。玩家在更早的选做关中取得的成果可用于其他解法，仍须遵守本关的元件限制。recommended 只决定快捷托盘的内容和顺序。函数抽象统一使用 bind。接线确定输入类型后，画布显示对应的局部变量。

特殊关卡可选填 only（仅允许的元件数组）、disabled（禁用的元件数组）、canAdd 和 canDelete（默认均为 true）。显式指定 only 的任务按清单顺序展示全部已解锁且可用的元件，不开放「全部元件」。题面写「用给定的元件……」并说明目标即可。课程自动生成的 dataOnly 只限制目录范围，仍保留「全部元件」。only 和 disabled 使用元件类别名，如 bind。普通关卡无需声明限制。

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

手机端点击顶部关卡标题打开前言。电脑端左上角打开地图，右上角单独提供前言按钮。前言标题栏只显示关卡序号和关卡名。前言和通关小结底部都提供地图入口。introHeading 是可选的小标题，与关卡名相同时不重复显示。单个示例突出公式或图注，多个对象并排对照。数轴、集合、推导关系等可在 `dist/ui/intro-figure.js` 中按关卡和任务 id 绘制，并提供文字说明。前言和配图讲解概念，可用独立例子。objective 只描述目标，覆盖所有案例。解题步骤放在 hints 中。

Player grading uses assessTask. Legacy behavior constructions run the same circuit on at least two cases. Workshop constructions check every stated obligation. Matching uses the declared types. Other constructions check the resulting values, including functions passed as arguments. Definitions apply the submitted function to fresh arguments, both Boolean branches or symbolic recurrence equations in each configured context. Proofs check the displayed proposition and its scope. Extra proof cases exercise the reference answer only. Every reference must pass all cases.

## 数学基础后半程

- Use either and absurd to eliminate disjunction and falsehood. Unpack introduces a local witness. Earlier proofs unlock contra and dne.
- choose、recur 与 induction 分别处理布尔分支、自然数递归与归纳证明。em 引入经典排中律。08-equivalence 的构造性任务禁用 em、dne。
- Use behavior to check computation after type checking. The flip rule checks both Boolean inputs. The rec and iterate rules check the initial value and the symbolic successor step.
- 这些检查针对随附任务的参数与表达式片段，不充当通用 Lean 验证器。新增题型时需同时补充判定与反例测试。

## 系列二与 Lean 核验

数学基础共 15 章，算术从第 16 章开始。「命题逻辑 I–IV」依次讲蕴含与否定、合取、析取、等价。「归纳 I–II」在数学基础中介绍分类、递归与数学归纳法。「归纳 III–IV」放在有理数之后，学习列表递归、强归纳与无穷递降，最后证明 √2 的无理性。

在 `tools/course/curriculum.mjs` 中按知识点安排章节和支线。同一系列内的章节编号按出现顺序生成，题库原章号只用于核对来源。超过 10 关时，优先在知识点之间分章，避免拆开同一证明的连续步骤。分章用简短的主题名加罗马数字，同一主题可以跨系列续编。同步更新 `dist/developer/curriculum.js` 的中英文标题和知识点。地图编号随顺序改变，跨关引用和存档使用稳定的关卡与任务 id。

通关小结按项目、关卡、任务和案例定位 Lean 报告。`proofWorkspace` 为 `workshop` 的任务由 `Workshop.lean` 和 `workshop-check.json` 核验。一般题库和前沿证明分别使用 `References.lean` 与 `Frontier.lean`，报告保存在 `verification.json`。原题库还包含退役题的声明。声明名中的案例与目标从零开始，`_law` 后缀指向可供后续使用的规律。内置答案的 Lean 核验与玩家线路的本地判定分别进行。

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
