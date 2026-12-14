"""Coherent phase-only modulation. Eight messages across three complex channel uses.
Symbols always have unit modulus. The ideal receiver knows actual gain and phase.
Run separately from radio.py, whose inputs are real and peak conventions differ.
"""
import numpy as np
from itertools import product
import csv
from radio import field_rotation, rational

def codebooks():
    X=np.array(list(product((-1,1),repeat=3)))
    k=np.arange(8)[:,None]
    R=field_rotation(3)
    V=X@R.T
    assert all(len(set(col))==8 for col in V.T)
    labels=np.argsort(np.argsort(V,axis=0),axis=0)
    mats={'BPSK': X.astype(complex),
          'QPSK_repeat':(X+1j*np.roll(X,1,axis=1))/np.sqrt(2),
          'psk_123':np.exp(1j*np.pi/4*k*[1,2,3]),
          'psk_135':np.exp(1j*np.pi/4*k*[1,3,5]),
          'reflect_phase':np.exp(1j*np.pi/2*(X@(2/3-np.eye(3)))),
          'F7_phase':np.exp(1j*np.pi/2*V),
          'rational_phase':np.exp(1j*np.pi/2*(X@rational(4,5).T)),
          'F7_ranks':np.exp(1j*np.pi/4*labels)}
    for name,C in mats.items():
        assert np.allclose(abs(C),1)
        distances=abs(C[:,None]-C[None,:])[np.triu_indices(8,k=1)]
        print(name,'minimum squared distance',np.min(np.sum(distances**2,axis=1)),'min product',np.min(np.prod(distances,axis=1)))
    print('F7 ranks',labels.tolist())
    return mats

def trials(N=400000):
    mats=codebooks()
    with open('phase_results.csv','w',newline='') as f:
        out=csv.writer(f)
        out.writerow(['environment','Eb_N0_dB','method','blocks','block_errors','block_error_rate'])
        for env,snr in [('independent',5),('independent',10),('independent',15),('correlated',10),('common',10),('no_fading',5),('one_survives',15),('phase_error',10)]:
            rng=np.random.default_rng(20261214)
            errors={k:0 for k in mats}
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
                for k,code in mats.items():
                    rx=gain*code[idx]*residual+noise
                    # All codeword entries have the same modulus. Nearest point maximizes correlation.
                    scores=(rx.real*gain)@code.real.T+(rx.imag*gain)@code.imag.T
                    errors[k]+=np.count_nonzero(idx!=np.argmax(scores,axis=1))
            for k,count in errors.items():
                out.writerow([env,snr,k,N,count,count/N])
            print(env,snr,{k:round(v/N*100,4) for k,v in errors.items()},flush=True)
            f.flush()
if __name__=='__main__':
    trials()
