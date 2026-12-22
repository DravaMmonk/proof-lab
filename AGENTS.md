网站使用静态部署。修改 dist 后运行 `node stamp.mjs`，提交时一并纳入 dist/index.html、dist/release.json 和 dist/changelog.json，让已打开的页面能检测更新。

## Game design principle

Every reusable part beyond the primitive rules must come from a player's own checked work. Introduce each new part through a producing task, then give the player a concrete reason to use it in a later puzzle. A construction can supply a closed value, a definition a function, and a proof a theorem. Preserve the route from each use back to the submitted circuit, its assumptions and its dependencies.

Keep direct unlocks confined to the primitive list in `dist/core/components.js`. Use task-level `creates` for parts and explicit references for results used in later premises. Keep main routes solvable without challenge rewards. Check both routes, alternate implementations and recovery from missing work in `tests/library.mjs`. See [the level guide](docs/levels-guide.md).

## 测试版与更新日志

- 版本号为 `0.b.c`，第一位固定为 0。以首次上线的 `0.1.0` 为起点。
- 按成功推送到 `origin/main` 的批次写日志。推送时保留本批最终版本号。默认从 `0.b.(c+1)` 开始，第一笔提交仍是该版本，本批每多一笔提交，末位加 1。失败推送、无变化的推送、重复构建和 gh-pages 部署不计数。
- 每次推送前由助手根据整批对玩家的实际影响判断更新体量。只有新增完整章节、核心玩法、重要系统，或多项改动合起来显著改变整体体验时，才在本批 `pending` 条目设置 `"minor": true`，从 `0.(b+1).0` 起算本批提交。日常修复、局部交互优化、文案和内部维护只升末位。提交数和代码行数不能单独作为升第二位的依据。复核时若不再满足条件，移除该标记。推送后标记自动清除。
- 每批只写一条面向玩家的中文摘要，在 dist/changelog.json 顶部的 `pending` 条目合并整理 `changes`，不要按提交拆成多条版本记录。先运行 `node stamp.mjs` 确定批次，编辑后再运行一次。版本号由脚本计算。
- 每次推送到 `origin/main` 前，重新检查自上次成功推送以来的全部提交和本次将纳入的改动。对照最终游戏体验复核本批日志，合并同类项，删除已撤回、重复或只涉及内部实现的内容。
- 按玩家关心的主题分类，每类用一两句中文说明现在能做什么、哪里更方便或修复了什么问题。每个 `changes` 字符串写成「分类｜摘要」，按实际内容选择分类。不要直接复制提交标题或罗列技术细节。确认游戏内显示正确并将整理结果随本批推送。
- 成功推送后、发布静态文件前再运行 `node stamp.mjs`，记录该批的提交边界并去掉“未推送”标识。生成文件随下一次实际改动一起提交，无需额外的版本提交。使用 `node test-versions.mjs` 验证规则。
