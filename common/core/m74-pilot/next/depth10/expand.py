"""Restore a public mask from the same seed and rejection rule used by keymake."""
from keymake import filename, width, W, n, hashlib, np
def expand(i,k):
    raw=filename(i,k).read_bytes()
    assert len(raw)==64+n*width and hashlib.sha256(raw[:-32]).digest()==raw[-32:]
    seed=raw[:32]
    dst=np.empty((2*n,width),np.uint8)
    dst[:n]=np.frombuffer(raw,np.uint8,offset=32,count=n*width).reshape(n,width)
    t=0;ctr=0
    while t<n:
        data=hashlib.shake_256(b'RS74-public-a-v1'+seed+ctr.to_bytes(4,'little')).digest(width*8192)
        a=np.frombuffer(data,np.uint8).reshape(8192,width).copy()
        shift=(width-1)*8
        a[:,-1]&=(1<<(W.bit_length()-shift))-1
        ok=a[:,-1]<(W>>shift)
        tied=np.flatnonzero(a[:,-1]==(W>>shift))
        # W has very small leading fractional part. Resolve remaining ties a byte at a time.
        for j in range(width-2,-1,-1):
            if not len(tied):break
            u=(W>>(j*8))&255
            ok[tied]=a[tied,j]<u
            tied=tied[a[tied,j]==u]
        kept=a[ok][:n-t]
        dst[n+t:n+t+len(kept)]=kept
        t+=len(kept);ctr+=1
    return dst.ravel()

