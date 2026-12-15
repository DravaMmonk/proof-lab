#!/bin/zsh -f
(
  export PATH="/opt/homebrew/bin:/usr/local/bin:$PATH"
  project="$HOME/Documents/ChatGPT/qed/proof-lab"
  if [[ "${0:t}" == preview.command && -f "${0:A:h}/preview.mjs" ]]; then
    project="${0:A:h}"
  fi
  if ! node "$project/preview.mjs"; then
    printf '\n预览未启动，请查看上方提示。按回车关闭窗口。'
    read -r answer
    exit 1
  fi
)
