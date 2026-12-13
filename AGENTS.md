网站使用静态部署。每次修改 dist 后，在发布前执行 node stamp.mjs，并一起提交更新的 dist/index.html 和 dist/release.json，使已打开的页面能检测新版本。
