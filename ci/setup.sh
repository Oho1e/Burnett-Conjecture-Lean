#!/usr/bin/env bash
set -euo pipefail
root="$RUNNER_TEMP/lean-4.36.0-linux"
archive="$RUNNER_TEMP/lean-linux.tar.zst"
curl --fail --location --silent --show-error --retry 4 --retry-all-errors \
  'https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-linux.tar.zst' -o "$archive"
echo "2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb  $archive" | sha256sum --check --status
tar --zstd -xf "$archive" -C "$RUNNER_TEMP"
unlink "$archive"
echo "$root/bin" >> "$GITHUB_PATH"
"$root/bin/lean" --version
df -h .
free -h
