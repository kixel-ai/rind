set -e
bash .tmp/dev/local.sh
mkdir -p .tmp/dev/loc/all; for i in 0 1 2 3; do for f in .tmp/dev/loc/$i/*.jsonl; do ln -sf "$PWD/$f" .tmp/dev/loc/all/$(basename $f); done; done
