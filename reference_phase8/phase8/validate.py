"""Fresh Monte Carlo check of 3 complex symbols per 3-bit message.
All eight messages are equiprobable. All code entries have unit modulus.
For each condition and block, all codes use the same message, fading and noise.
"""
import numpy as np
import csv
from collections import Counter
from search_phase import search

def tables():
    chosen=search()['bound10']
    # Prove the cycle structure. F8 labels are assigned AFTER the finite search.
    P=chosen[:,1]
    assert np.array_equal(P[P[P]],np.arange(8))
    assert np.array_equal((-chosen[:,2])%8,P[P])
    T=np.column_stack([np.arange(8),P,P[P]])
    k=np.arange(8)[:,None]
    return {'repeat':k*[1,1,1]%8,'linear135':k*[1,3,5]%8,'linear123':k*[1,2,3]%8,'cyclic':T}

def main():
    book=tables()
    roots=np.exp(2j*np.pi*np.arange(8)/8)
    mats={name:roots[c] for name,c in book.items()}
    for name,c in book.items():
        d=(c[:,None,:]-c[None,:,:])[np.triu_indices(8,k=1)]%8
        print(name,Counter(tuple(map(int,x)) for x in np.sort(np.minimum(d,8-d),axis=1)))
    scenarios=[('independent',5),('independent',10),('independent',15),('correlated',10),('common',10),('phase_error',10),('one_survives',15),('no_fading',5)]
    with open('validation.csv','w',newline='') as f:
        out=csv.writer(f)
        out.writerow(['environment','Eb_N0_dB','method','blocks','block_errors','block_error_rate','rate_minus_cyclic','paired_SE'])
        for ix,(env,snr) in enumerate(scenarios):
            rng=np.random.default_rng(81451+ix)
            N=4000000 if (env=='independent' and snr==15) else 2000000
            errors={k:0 for k in mats}
            discord={k:0 for k in mats}
            for start in range(0,N,10000):
                n=min(N-start,10000)
                idx=rng.integers(8,size=n)
                def cn(s):
                    return (rng.normal(size=s)+1j*rng.normal(size=s))/np.sqrt(2.)
                H=cn((n,3))
                common=cn((n,1))
                if env=='correlated':
                    H=np.sqrt(.8)*common+np.sqrt(.2)*H
                if env=='common':
                    H=np.repeat(common,3,axis=1)
                if env=='no_fading':
                    H[:]=1.
                if env=='one_survives':
                    H=np.eye(3)[rng.integers(3,size=n)]
                gain=np.abs(H)
                noise=cn(H.shape)*10**(-snr/20)
                residual=np.exp(1j*rng.normal(size=H.shape)*np.deg2rad(10)) if env=='phase_error' else 1.
                flags={}
                for k,code in mats.items():
                    rx=gain*code[idx]*residual+noise
                    scores=(rx.real*gain)@code.real.T+(rx.imag*gain)@code.imag.T
                    flags[k]=(idx!=np.argmax(scores,axis=1))
                    errors[k]+=np.count_nonzero(flags[k])
                for k in flags:
                    discord[k]+=np.count_nonzero(flags[k]!=flags['cyclic'])
            for k,count in errors.items():
                diff=(count-errors['cyclic'])/N
                se=np.sqrt((discord[k]/N-diff**2)/(N-1))
                out.writerow([env,snr,k,N,count,count/N,diff,se])
            print(env,snr,{k:round(float(v/N*100),5) for k,v in errors.items()},flush=True)
            f.flush()
if __name__=='__main__':
    main()
