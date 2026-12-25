"""One private allocation, reused in disjoint phases of one public evaluator."""
import numpy as np, math
from maps10 import checkmem
TAIL=(4,10,74,2632,6)
# F uses (2,36), B1/B2 use (4,20) and B3 takes (2,19).
CAPACITY=80*math.prod(TAIL)
storage=None
def pool():
    global storage
    if storage is None:
        checkmem(8*(CAPACITY+8))
        b=np.empty(CAPACITY+8,np.uint64)
        i=(-b.ctypes.data//8)%8
        storage=b[i:i+CAPACITY]
    assert storage.ctypes.data%64==0
    return storage
def weights(blocks,h):
    size=blocks*h*math.prod(TAIL)
    assert 0<size<=CAPACITY
    return pool()[:size].reshape((blocks,h,*TAIL))
def scratch(offset,size):
    assert 0<=offset and offset+size<=CAPACITY and offset%8==0
    return pool()[offset:offset+size]

