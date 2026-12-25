#!/usr/bin/env bash
# Launch with an isolated accounting group. This wrapper never calls sudo.
set -euo pipefail
cd "$(dirname "$0")/../.."
action=${1:-check}
mode=${2:-quick}
case "$action" in check|build|all|E1|E2|E3|E4) ;; *) exit 2;; esac
case "$mode" in quick|full) ;; *) exit 2;; esac
py=$(command -v "${PYTHON:-python3}")
work=$(realpath -m "${ART_WORK:-$PWD/../artifact-runs}")
config=$(realpath -e "${ART_CONFIG:-$PWD/common/config.json}")
unit="fhe-$action-$mode-$(date +%s)-$$"
opt=(--uid="$(id -u)" --gid="$(id -g)" --working-directory="$PWD"
    --unit="$unit" --collect -p UMask=0077 -p LimitNOFILE=65536 -p TasksMax=8192
    -p IOAccounting=yes -p CPUAccounting=yes -p MemoryAccounting=yes -p LimitMEMLOCK=infinity
    -E PATH="$PATH" -E HOME="$HOME" -E ART_WORK="$work" -E ART_CONFIG="$config")
if [[ $action == check || $action == build ]]; then
    opt+=(--wait --pipe --quiet)
else
    echo "Monitor with journalctl -fu $unit.service"
fi
exec systemd-run "${opt[@]}" "$py" -Bu "$PWD/common/scripts/start.py" "$action" "$mode"
