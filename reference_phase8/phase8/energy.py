"""Estimate Eb/N0 for 1% error in the fading simulation. No battery model."""
import numpy as np
from csv import writer
def sweep():
    P=np.array([0,2,5,7,3,1,6,4])
    tables=[np.arange(8)[:,None]*[1,2,3]%8,np.column_stack([np.arange(8),P,P[P]])]
    code=np.exp(1j*np.pi*np.array(tables)/4)
    results=[]
    with open('energy.csv','w',newline='') as f:
        out=writer(f)
        out.writerow(['replicate','linear123_required_dB','cyclic_required_dB','saving_dB'])
        for trial in range(20):
            rng=np.random.default_rng(216000+trial)
            n=100000
            m=rng.integers(8,size=n)
            gains=rng.exponential(1,size=(n,3))**.5
            z=(rng.normal(size=(n,3))+1j*rng.normal(size=(n,3)))/np.sqrt(2)
            bounds=[]
            for C in code:
                # The nearest other code competes if 2 Re <z,d> >= ||d||^2 sqrt(Eb/N0).
                # For each random block compute the exact threshold on sqrt(Eb/N0).
                b=np.zeros(n)
                for j in range(1,8):
                    d=gains*(C[(m+j)%8]-C[m])
                    t=2*np.real(np.sum(z.conj()*d,axis=1))/np.sum(abs(d)**2,axis=1)
                    b=np.maximum(b,t)
                bounds.append(20*np.log10(np.quantile(b,.99)))
            results.append([*bounds,bounds[0]-bounds[1]])
            out.writerow([trial,*results[-1]])
    x=np.array(results)
    print('Average dB and estimated standard error:',x.mean(0),x.std(0,ddof=1)/np.sqrt(len(x)))
    print('Mean-model relative energy difference at the same 1% error:',1-10**(-x[:,2].mean()/10))

if __name__=='__main__': sweep()
