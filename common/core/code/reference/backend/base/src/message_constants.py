"""Public constants in the declared message slots, with zero padding."""
import numpy as np
from diagnostic_bootstrap import Cipher


def add_message_constant(ev,c,embedding,heads,value,t0):
    """Plaintext addition only: no level, evaluation key or secret is used."""
    heads=np.asarray(heads,dtype=int)
    slots=np.zeros(ev.A.n,dtype=complex)
    slots[heads]=complex(value)
    slots[embedding.conjugate[heads]]=complex(value).conjugate()
    encoded=embedding.encode(slots,ev.q/t0)
    return Cipher(ev.A.normalize(c.c0+encoded,c.modulus),c.c1.copy(),c.modulus)
