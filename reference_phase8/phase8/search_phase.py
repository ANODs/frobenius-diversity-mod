"""Finite search for three transmissions of eight messages on 8-PSK.
Each column is a permutation. Relabel the first column by the message index.
Use phase rotation and reflection in the remaining columns to fix 0 and
order the first and last entries, then swap these two columns if necessary.
"""
from itertools import permutations
import numpy as np
from phase import codebooks

def search():
    P=np.array([(0,)+s for s in permutations(range(1,8)) if s[0]<s[-1]],dtype=int)
    assert len(P)==2520
    a,b=np.triu_indices(8,k=1)
    chord2=np.array([0,2-2**.5,2,2+2**.5,4,2+2**.5,2,2-2**.5])
    D=chord2[(P[:,a]-P[:,b])%8]
    assert np.array_equal(P[0],np.arange(8))
    # independent Rayleigh fading; pairwise-error proxy at 10 dB, and high-SNR proxy.
    W=1/(1+2.5*D)
    best={'bound10':(1e9,None),'high_snr':(1e9,None),'maxmin':(1e9,None)}
    count=0
    for i in range(len(P)):
        prod=D[i:]* (D[i]*D[0])
        score={'bound10':np.sum(W[i:]*(W[i]*W[0]),axis=1),
               'high_snr':(1/prod).sum(1),'maxmin':-prod.min(1)}
        for name,v in score.items():
            idx=np.argmin(v)
            if v[idx] < best[name][0]-1e-12:
                best[name]=float(v[idx]),P[[0,i,i+idx]].T
        count+=len(prod)
    print('candidates after symmetry reduction:',count)
    for name,(score,C) in best.items():
        print(name,score,C.tolist())
        dd=chord2[(C[a]-C[b])%8]
        print('min squared product =',dd.prod(1).min(),'high_snr =',np.sum(1/dd.prod(1)),'bound10 =',np.sum(1/(1+2.5*dd).prod(1)))
    return {name:C for name,(_,C) in best.items()}
if __name__=='__main__': search()
