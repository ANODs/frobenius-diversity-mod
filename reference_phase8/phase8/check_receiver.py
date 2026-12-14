"""Cross-check the C header against direct complex Euclidean distance using NumPy."""
import ctypes as ct
from pathlib import Path
import tempfile
import subprocess
import numpy as np

def main():
    source = r'''
#include "phase8.h"
void batch(int n, const float *in, const float *gains, int *out) {
    for (int i=0; i<n; i++) {
        phase8_complex y[3], h[3];
        for (int j=0; j<3; j++) {
            int k=6*i+2*j;
            y[j]=(phase8_complex){in[k],in[k+1]};
            h[j]=(phase8_complex){gains[k],gains[k+1]};
        }
        out[i]=phase8_decode(y,h);
    }
}
'''
    with tempfile.TemporaryDirectory() as d:
        libpath=Path(d)/'receiver.so'
        subprocess.run(['cc','-I',str(Path(__file__).parent),'-std=c99','-Wall','-O2','-fPIC','-shared','-x','c','-','-o',str(libpath)],input=source.encode(),check=True)
        lib=ct.CDLL(str(libpath))
        lib.batch.argtypes=[ct.c_int,ct.c_void_p,ct.c_void_p,ct.c_void_p]
        lib.batch.restype=None
        rng=np.random.default_rng(12837)
        P=np.array([0,2,5,7,3,1,6,4])
        C=np.exp((np.pi*1j/4)*np.column_stack([np.arange(8),P,P[P]]))
        N=100000
        def cn():
            return (rng.normal(size=(N,3))+1j*rng.normal(size=(N,3)))/np.sqrt(2)
        h=cn().astype('complex64')
        y=(h*C[rng.integers(8,size=N)]+cn()/np.sqrt(10)).astype('complex64')
        out=np.zeros(N,np.int32)
        lib.batch(N,y.ctypes.data,h.ctypes.data,out.ctypes.data)
        brute=np.argmin(np.sum(abs(y[:,None,:]-h[:,None,:]*C)**2,axis=2),axis=1)
        misses=np.count_nonzero(out!=brute)
        print(f'{misses} discrepancies among {N} noisy blocks')
        assert misses==0

if __name__=='__main__': main()
