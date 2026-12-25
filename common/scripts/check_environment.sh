#!/usr/bin/env bash
set -euo pipefail
exec "${PYTHON:-python3}" -Bu "$(dirname "$0")/start.py" check "$@"
