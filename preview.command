#!/bin/zsh -f
(
  export PATH="/opt/homebrew/bin:/usr/local/bin:$PATH"
  if ! node "${0:A:h}/tools/preview/preview.mjs"; then
    printf '\n预览未启动，请查看上方提示。按回车关闭窗口。'
    read -r answer
    exit 1
  fi
)
