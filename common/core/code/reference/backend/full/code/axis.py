from gate import *
from concurrent.futures import ThreadPoolExecutor
from resource_sampler import ResourceSampler
import resource,socket,gc
from adaptive import build,runner,np,AxisSink
from engine import AxisEvaluator
from lib import aux_words
def same(a,b):
    check(a.modulus==b.modulus and np.array_equal(a.c0,b.c0) and np.array_equal(a.c1,b.c1),'ciphertext mismatch')
