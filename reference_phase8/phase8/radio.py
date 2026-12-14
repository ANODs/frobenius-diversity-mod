"""Small transmission experiment. Symbols +/-1. The receiver knows all gains.
No error-correction code. Three real dimensions per symbol vector, one bit/dimension.
The block-error criterion uses a joint maximum likelihood decoder.
"""
import csv
from itertools import product
import numpy as np

def field_rotation(d):
    i=np.arange(1,d+1)
    return 2/np.sqrt(2*d+1)*np.sin(2*np.pi*np.outer(i,i)/(2*d+1))

def rational(m,n):
    a,b,c=m*(m+n),n*(m+n),m*n
    return np.array([[a,b,c],[b,-c,-a],[c,-a,b]],float)/(m*m+m*n+n*n)

def trials(samples=400_000):
    methods={'plain':np.eye(3),'F7':field_rotation(3),'rational_4_5':rational(4,5),
      'rational_1_2':rational(1,2), 'reflect3':2/3-np.eye(3)}
    alphabet=np.array(list(product((-1,1),repeat=3)))
    delta=np.array([v for v in product((-1,0,1),repeat=3) if any(v)])
    codes={name:alphabet@R.T for name,R in methods.items()}
    for name,R in methods.items():
        assert np.allclose(R@R.T,np.eye(3))
        print(name,'peak/mean power',np.max(codes[name]**2),'minimum product on half-differences',np.min(abs(np.prod(delta@R.T,axis=1))))
    with open('radio_results.csv','w',newline='') as f:
        out=csv.writer(f)
        out.writerow(['environment','Eb_N0_dB','constraint','transform','blocks','block_errors','block_error_rate','bit_error_rate'])
        for env,snr,mode in [('independent',10,'mean'),('independent',15,'mean'),('independent',10,'peak'),('common',10,'mean'),('no_fading',5,'mean')]:
            rng=np.random.default_rng(20261213)
            errors={k:np.zeros(2,dtype=np.int64) for k in methods}
            for start in range(0,samples,10000):
                N=min(10000,samples-start)
                idx=rng.integers(len(alphabet),size=N)
                fades=np.sqrt(rng.exponential(1,(N,3)))
                if env=='common':
                    fades=np.broadcast_to(fades[:,:1],(N,3))
                elif env=='no_fading':
                    fades=np.ones((N,3))
                noise=rng.normal(size=(N,3))*np.sqrt(.5/10**(snr/10))
                for k,code in codes.items():
                    if mode=='peak':
                        code=code/np.max(np.abs(code))
                    rx=fades*code[idx]+noise
                    # squared distance of each candidate, ignoring constant ||rx||^2
                    cost=(fades**2)@(code**2).T-2*(rx*fades)@code.T
                    guess=np.argmin(cost,axis=1)
                    errors[k]+=(np.count_nonzero(guess!=idx),np.count_nonzero(alphabet[guess]!=alphabet[idx]))
            for k,(b,e) in errors.items():
                row=[env,snr,mode,k,samples,int(b),float(b/samples),float(e/(3*samples))]
                print(row)
                out.writerow(row)
            f.flush()

if __name__=='__main__':
    trials()
