"""Check nonconstant linear phase schedules on an independent seed."""
import csv
from itertools import combinations_with_replacement
import numpy as np
from validate import tables

def rotations():
    classes=set()
    for v in combinations_with_replacement(range(1,5),3):
        if not any(j%2 for j in v):
            continue
        classes.add(min(tuple(sorted(min(j*i%8,(-j*i)%8) for j in v)) for i in (1,3,5,7)))
    assert len(classes)==9
    codes={''.join(map(str,v)): np.arange(8)[:,None]*v%8 for v in sorted(classes)}
    codes['cyclic']=tables()['cyclic']
    return {k:np.exp(2j*np.pi*c/8) for k,c in codes.items()}

def main():
    mats=rotations()
    with open('linear.csv','w',newline='') as f:
        out=csv.writer(f)
        out.writerow(['Eb_N0_dB','method','blocks','block_errors','rate','rate_minus_cyclic','paired_SE'])
        for snr in [5,10,15]:
            rng=np.random.default_rng(10860+snr)
            N=4000000 if snr==15 else 2000000
            errors={k:0 for k in mats}
            discord={k:0 for k in mats}
            for start in range(0,N,10000):
                n=min(N-start,10000)
                idx=rng.integers(8,size=n)
                gain=np.sqrt(rng.exponential(1,(n,3)))
                noise=(rng.normal(size=(n,3))+1j*rng.normal(size=(n,3)))/np.sqrt(2*10**(snr/10))
                flags={}
                for k,code in mats.items():
                    rx=gain*code[idx]+noise
                    scores=(rx.real*gain)@code.real.T+(rx.imag*gain)@code.imag.T
                    flags[k]=(idx!=np.argmax(scores,axis=1))
                    errors[k]+=np.count_nonzero(flags[k])
                for k in flags:
                    discord[k]+=np.count_nonzero(flags[k]!=flags['cyclic'])
            for k,count in errors.items():
                diff=(count-errors['cyclic'])/N
                se=np.sqrt((discord[k]/N-diff**2)/(N-1))
                out.writerow([snr,k,N,count,count/N,diff,se])
            print(snr,sorted(errors.items(),key=lambda x:x[1]),flush=True)
            f.flush()
if __name__=='__main__': main()
