#!/bin/bash
set -euo pipefail
umask 077
src=$(dirname "$(realpath "$0")")
base=$ART_ROOT
source "$base/scripts/vm-env.sh"
export GOMAXPROCS=48 GOMEMLIMIT=32GiB OMP_WAIT_POLICY=PASSIVE GOMP_SPINCOUNT=0
export RS_ARITH_LIBRARY=librsarith.core20.so
cd "$JOB"
case "$1" in
 stage) exec "$PY" -Bu "$src/stage.py";;
 messages) exec "$PY" -Bu "$src/fiveenv.py";;
esac
case "$CASE" in
 rs64)
  c=$base/rs64-l1-repair/complete64
  export ROOT=$c PYTHONPATH="$c/code/reference:$c/scripts"
  if [[ $1 = online ]];then
   read -ra flags < "$src/flags.txt"
   cd "$c"
   exec "$PY" -Bu scripts/online.py "$JOB/runs/all64-$SEED" "$JOB/runs/test-$SEED" --threads 48 --variants tensor3 --weights-gib 12 --tile 16 --shards 0 --cycles 2 --checkpoints "${flags[@]}"
  fi
  if [[ $1 = verify ]];then exec "$PY" -Bu "$src/validate.py" "$SEED";fi
  ;;
 rs74|rs10)
  cd m74-pilot
  export RS_PAIR_LIB=next/bunch37.so RS_MATRIX_LIB=next/mat48.so RS_GRAPH=shrink7 RS_FLOW_LIB=next/one35flow.so RS_RAW_LIB=next/one35flow.so RS_EDGE144=1
  export PYTHONPATH="$PWD/next/dc24:$PWD/next/wide:$PWD/next:$PWD:$base/dense-key-test/core27/scripts:$base/formal-20261223:$PYTHONPATH"
  if [[ $SERIES = j850 ]];then export RS_GRAPH=sh30;fi
  if [[ $CASE = rs10 ]];then
   export PYTHONPATH="$PWD/next/depth10:$PYTHONPATH"
   if [[ $1 = online || $1 = verify || $1 = imports ]];then
    export PYTHONPATH="$PWD/next/cache10:$PWD/next/fast10:$PYTHONPATH"
    export RS_BATCH=1 RS_HOLD=1 RS_ADD=1 RS_DIGITS=1 RS_TEAM=48 RS_BATCH_LIB=next/fast10/widebatch.so RS_SPECTRAL_LIB=next/fast10/widebatch.so OMP_NUM_THREADS=48
    if [[ $1 = imports ]];then exec "$PY" -Bu "$src/checkimports.py";fi
    if [[ $1 = online ]];then exec "$PY" -Bu "$src/tenrun.py";fi
    exec "$PY" -Bu "$src/checkten.py"
   fi
  else
   export RS_NESTED=1 RS_QUOTIENT=1 RS_DIGITS=1 RS_BATCH=1 RS_HOLD=1 RS_LIFT=1 RS_ENTRY=1 RS_SHORT=1 RS_BATCH_LIB=next/one35batch.so RS_DIAGONAL=1 RS_ADD=1 RS_SHARED=1
   export RS_CASE=next/evenfull RS_TRIAL=measured GOMEMLIMIT=3GiB
   if [[ $1 = online ]];then exec "$PY" -Bu next/dc24/two.py;fi
   if [[ $1 = verify ]];then exec "$PY" -Bu next/assess_two.py;fi
  fi
  ;;
 std15) exec "$src/../ck15" "$CASE" "$1";;
 fit16|wide16) exec "$src/../ck2" "$CASE" "$1";;
 ck10) exec "$src/../ck10" depth35 "$1";;
 *) exit 1;;
esac
case "$1" in
 keys) exec "$PY" -Bu "$src/makekeys.py";;
 checkplan) exec "$PY" -Bu "$src/plan.py" --tables-only;;
 plan) exec "$PY" -Bu "$src/plan.py";;
 imports) exec "$PY" -Bu "$src/checkimports.py";;
 inspect) exec "$PY" -Bu "$src/inspect_env.py";;
 *) exit 1;;
esac
