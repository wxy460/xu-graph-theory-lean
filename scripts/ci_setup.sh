set -euo pipefail
curl --fail --silent --show-error --location https://elan.lean-lang.org/elan-init.sh | sh -s -- -y --default-toolchain none
echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
export PATH="$HOME/.elan/bin:$PATH"
lake --version
lake exe cache get $(git grep -h '^import Mathlib\.' -- 'XuGraph/*.lean' 'vendor/FourColor/*.lean' 'scripts/Export.lean' | awk '{print $2}' | sort -u)
