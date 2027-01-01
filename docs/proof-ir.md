# 证明图 v1

运行 `node --test tests/*.mjs test-versions.mjs` 检查关卡。用 `node tools/verification/export-proofs.mjs > references.json` 生成各任务参考方案的 JSON 数组。开发者菜单「导出本关配置」内可另行下载当前任务的单个对象。两种输出使用同一格式。生成物不进入玩家档案。

## 数据边界

1. 关卡与档案继续以原格式保存。校验画布结构、元件许可和前置条件后，由 proof-ir.js 的 lower 按案例编译。节点顺序用于分配显示名称，引用只用编号。坐标、缩放、档案名均不参与推断。
2. proof.js 的 checkGraph 只接受由本地课程生成的图。每次重新创建约束、局部作用域和计算检查，annotate 生成可序列化的类型表。assess 另行决定子目标教学任务是否通过。
3. lean-preview.js 的 preview 读取带标注的图，生成教学用例和画布文本。文本不参与判定。预览有长度保护，省略号和未解输入都不能当作有效代码提交。
4. proof-package.js 包装各案例。导出的 JSON 仅用于诊断，禁止直接当作可信证明或档案导入。未来接收远程提交时必须从服务端固定的课程版本重建题目、可用工具和前置定理，校验节点、引用、无环性与大小上限，重新生成类型与证据。

## 字段约定

An earned part's `origins` entry names a stable level and task. A single submission can supply both a definition and the laws verified for it. A given card or a task-specific rule may have several `origins` if its Lean term combines earlier declarations. Each identifies a specific case and goal. `citedBy` in the compiled course drives the reverse links. The numeric course index is transient.

For computation, `programs` holds the circuits invoked by a graph, including nested definitions. Each body has its own root, reachable nodes and ordered inputs. A null input binds an argument, while a literal names a closed constant. Calls use isolated binding environments and share a finite evaluation budget. A profile stores the submitted boards. The runtime rebuilds the library and propagates missing evidence and classical dependencies before lowering a player's graph. The offline exporter creates a separate graph from the installed reference answers.

- qed.task 的 level、task 是稳定编号。policy 是本地元件范围和画布检查快照。origins 给出直接用到的衍生规则在课程中的出处，不代表已完成传递公理审计。
- cases 按配置顺序排列。index 从 0 起。exercisePassed 表示单案例教学判定，judgments 记录成功展开的子目标。proof 是 qed.proof。未知版本应拒绝处理。
- context 为原始课程声明。given 保留给定项、常量及旧式局部输入。nodes 的 op 为规则，args 按前提顺序引用项，null 表示缺口。binds 指向绑定的局部变量。positions 是显式指定的等式替换位置。共享子图只保存一次，允许保留未接入目标的片段。
- 可选的 `laws` 按元件标识记录本题规则。每项的 `term` 指向原声明，`type` 保留完整类型，`arity` 指定接收的参数个数。图中用一个节点表示对这条规则的调用，参数顺序与原声明一致。零输入的规则输出完整定理。本题可用的规则未必参与证明，计算依赖时仍按目标回溯。
- `¬P` 和 `P ↔ Q` 属于显示简写。证明图分别保留 `P → False` 和 `(P → Q) ∧ (Q → P)`，已有的函数、合取和作用域检查同样适用。
- goals 的 statement 是原始目标，root 指向结果。事实表 facts 按引用编号保存类型、前提类型、自由局部变量和替换动机。types 的下标从 0 起。量词使用 name、dom、body，二元构造使用 left、right，原子和未决变量保留 text。rules 仅统计从目标可达的规则。
- verification.local 反映所有目标的本地检查，含函数行为要求。展开子目标可以让 exercisePassed 为真，同时 local 仍为假。verification.lean 固定为 unchecked。

### 个人元件与归纳

`dist/course/origin-index.js` 从当前个人解法的所有目标向前追溯。只有出现在 `ir.used` 中的输入与 `ir.rules` 中的规则才计入。题设规则的 `origins` 可指向同关前一段、另一关的提交或多目标证明中的指定目标。同一份提交只列一次，保留所有引用它的入口。没有个人来源的前提和直接使用的基础操作分列显示。

自然数归纳可以使用含有全称量词的归纳命题，如 `∀ n, ∀ m, P n m`。检验初值和后继步时只代换自由出现的归纳变量，内层量词的局部变量保持作用域。另一种方式是把两份归纳命题合取，同时推进。

## 新课程的接线与验证

`workshop` 保存课程定义的数学条件。`rules` 里的 `$0`、`$1` 等指向实际目标端口收到的值。`models` 覆盖所有输入，`recurrence` 则指定零步或空表，以及对任意先前结果都要成立的一般步骤。`independent` 关闭挑战中的类型预选与代换建议。所有这些字段都从本地课程读取。玩家提交的文件只能提供画布。

`programs` 按需要收集已经验证的个人定义。自由构造的内分点必须实际执行。具有唯一值的标准运算可以用已经建立的规律化简。浏览器只对支持的片段作出判定，无法证明的符号比较不能算作成功。检查循环和局部变量时遍历每个输入，包括带三个对象参数的定理。

`workshop-check.json` 绑定课程作者文件、共用判题器、工具链和 `Workshop.lean`。离线核验覆盖内置方案及其数学条件。玩家画布仍由浏览器独立检查。

## 后续适配

先固定 Lean 工具链和导入集，把课程声明与原子解析成受限语法，按绑定编号生成无捕获的变量。只遍历目标可达部分，拒绝缺口、未解类型和未知规则。对函数构造任务另建计算规格。检查声明与预期题意一致，再核验公理、定理来源和禁用规则。不要执行玩家提供的代码字符串。将核验结果绑定到课程、工具链和提交内容的摘要，并保留案例、目标与节点的诊断映射。

## Offline verification

Prepare both pinned projects as described in the repository README. Run `node tools/verification/verify.mjs`, `node tools/verification/replay.mjs`, `node tools/verification/workshop.mjs`, `node stamp.mjs`, `python3 -B tools/content/bundle.py` and `npm test` in that order. Never pass user submissions to these scripts.

A probe reads the trial attached to a single source ID in the trusted task. Lowering preserves the type, proof, and explanation. Disconnecting the trial input leaves an open goal. Moving the wire to another instance replaces the evidence even if both terms have the same type. Nothing in a player save can add a certificate.

The verifier rebuilds the reference graphs and checks the resulting file in a temporary directory. It checks all trial certificates, supplied constants in series 2 onward, function equations, and the guard_hyp and guard_target exercises closed by the next task. Each named check may depend only on propext, Quot.sound and Classical.choice. The constructive equivalence exercise also forbids Classical.choice.

The hashes in dist/generated/verification.json cover the toolchain and package pins, course, proof helpers, conversion code and both generated Lean files. The independent checker report binds the frontier source, toolchain, package manifest and replay script. The verifier checks conditional statements in their declared context. It does not discharge the hypotheses of a conditional exercise or certify any individual player submission.

The annotated graph exposes `used` as the set of IDs reachable from all goal roots, including local binders. The game recomputes it for each board. In an axiom review a well-typed term can have `verification.local` true and `exercisePassed` false. The review traces the submitted wiring and the catalog of audited constants. Only the offline reference has a Lean axiom report.


A task inherits the level's `proofWorkspace`. The default project supplies `References.lean`. A level marked `frontier` uses `Frontier.lean` and its own imports. References can only call preceding declarations in the same project. The two sources never import one another. See [the replay guide](lean-replay.md).

The frontier trace visits the checked declaration bodies and types, starting at the final term. It rejects unknown axioms and checks the required and excluded constants. When auditing another root, a previously checked subtree can only be skipped after the current root has independently reached every permitted axiom. This preserves the separate dependency report for each answer.
