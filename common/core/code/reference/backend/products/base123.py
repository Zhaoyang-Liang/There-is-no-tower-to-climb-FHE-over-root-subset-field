from init122 import *
def evaluator(root,threads=4):
    return build(root,threads=threads,group=2,tile=1,width=3 if read(root/'manifest.json')['m']==8 else 15,preload=False,reuse_plans=False,trace_spectra=False,key_spectra=False,transpose=False,degree_maps=False,select_merge=True)
