#!/usr/bin/env bash
set -euo pipefail
exec "${PYTHON:-python3}" -Bu "$(dirname "$0")/../../common/scripts/start.py" E4 "$@"
