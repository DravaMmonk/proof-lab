#!/bin/zsh -f
export PATH="/opt/homebrew/bin:/usr/local/bin:$PATH"
cd "${0:A:h}" || exit 1
if ! node tools/preview/remote.mjs; then
  printf '\n远程预览未启动，请查看上方提示。按回车关闭窗口。'
  read -r answer
  exit 1
fi
