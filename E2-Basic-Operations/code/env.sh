set -euo pipefail
dir=$PWD
source ../../../scripts/vm-env.sh
export JOB=$dir/active RECORD=$dir/setup CASE=rs10 SERIES=basic
export GOMAXPROCS=48 GOMEMLIMIT=32GiB OMP_WAIT_POLICY=PASSIVE GOMP_SPINCOUNT=0
export RS_ARITH_LIBRARY=librsarith.core20.so
cd "$JOB/m74-pilot"
export RS_PAIR_LIB=next/bunch37.so RS_MATRIX_LIB=next/mat48.so RS_GRAPH=shrink7 RS_FLOW_LIB=next/one35flow.so RS_RAW_LIB=next/one35flow.so RS_EDGE144=1
export PYTHONPATH="$PWD/next/fast10:$PWD/next/depth10:$PWD/next/dc24:$PWD/next/wide:$PWD/next:$PWD:$ROOT/dense-key-test/core27/scripts:$ROOT/formal-20261223:$ROOT/final10/src:$PYTHONPATH"
export RS_BATCH=1 RS_HOLD=1 RS_ADD=1 RS_DIGITS=1 RS_TEAM=48 RS_BATCH_LIB=next/fast10/widebatch.so RS_SPECTRAL_LIB=next/fast10/widebatch.so OMP_NUM_THREADS=48
