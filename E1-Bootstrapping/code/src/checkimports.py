# Construct only the public context. No key, encryption or bootstrap.
from fiveenv import *
if deep:
    import keymake
    write(keymake.p/'results/keygen.json',dict(tag=keymake.tag))
    from cached import Cached
    import run,batcher,seedrows
    print(run.__file__,batcher.__file__)
    assert 'fast10' in run.__file__ and 'cache10' in batcher.__file__
else:
    import two
    print(two.run,two.root)
