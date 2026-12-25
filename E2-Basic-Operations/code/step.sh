#!/bin/bash
set -euo pipefail
here=$PWD
cd work
wd=$PWD
source ../../../scripts/vm-env.sh
cd "$wd"
export JOB=$wd/active RECORD=$wd/setup SERIES=basic GOMAXPROCS=48 GOMEMLIMIT=32GiB
src="$ROOT/final10/src"
if [[ $1 = stage ]];then
    mkdir active setup
    if [[ $CASE = rs10 ]];then bash "$src/task.sh" stage;fi
    bash "$src/task.sh" messages
    if [[ $CASE = rs10 ]];then
        d=active/m74-pilot/next/evenfull/input
        mkdir -p "$d"
        cp "$src/74.json" "$d/manifest.json"
        bash "$src/task.sh" checkplan
    fi
elif [[ $CASE = ck10 ]];then
    if [[ $1 = keys ]];then "$here/ck" keys;else "$here/ck" run >ck.json;fi
else
    source "$here/env.sh"
    if [[ $1 = keys ]];then "$PY" -Bu "$here/rskeys.py";else "$PY" -Bu "$here/rs.py";fi
fi
