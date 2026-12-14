"""Lossless block coding test on fixed-point sensor data; also test float32 bit patterns.
The input to the codec, not the original decimal UCI text, must round-trip exactly.
Requires numpy, zstandard. Fetch UCI HAR (dataset 240) as har.zip.
"""
import csv
from io import BytesIO
from zipfile import ZipFile
from itertools import product
import numpy as np
import zstandard as zstd

def operators():
    # Multiplication by a and b=a^2-2 on the integral basis 1,a,a^2 of Q(zeta_7)^+.
    A=np.array([[0,0,1],[1,0,2],[0,1,-1]])
    E=np.eye(3,dtype=np.int64)
    B=A@A-2*E
    unit=[]
    for i,j in product(range(-2,3), repeat=2):
        T=np.rint(np.linalg.matrix_power(A,i)@np.linalg.matrix_power(B,j)).astype(np.int64)
        if (i or j) and np.max(np.abs(T))<=4:
            unit.append(T)
    # Equal-sized reference dictionary of elementary row operations.
    simple=[]
    for coef in [1,-1,2,-2,3,-3]:
        for i,j in product(range(3),repeat=2):
            if i==j: continue
            T=E.copy()
            T[i,j]=coef
            simple.append(T)
    def pack(U):
        T=np.stack([E]+U)
        inv=np.rint(np.linalg.inv(T)).astype(np.int64)
        assert np.all(T@inv==E)
        return T,inv
    return {'baseline':pack([]),'F7':pack(unit),'shears':pack(simple[:len(unit)])}

def preprocess(arr,bits):
    if bits==16:
        x=np.rint(8192*arr).astype(np.int64)
        assert x.min()>=-32768 and x.max()<=32767
        return x & 65535
    u=arr.astype('<f4').view('<u4').astype(np.int64)
    return u ^ np.where(u>>31,2**32-1,2**31)

def run(arr,bits,kind,out):
    x=preprocess(arr,bits)
    mask=2**bits-1
    w=bits//8
    Z=zstd.ZstdCompressor(level=6)
    dZ=zstd.ZstdDecompressor()
    dt='<u'+str(w)
    raw=x.size*w
    print(kind,bits, 'raw',raw,flush=True)
    total=sum(len(Z.compress(a.astype(dt).tobytes())) for a in x)
    out.writerow([kind,bits,'zstd_only',raw,total,'',''])
    ops=operators()
    # delta residues of samples 1 through 127. Keep the 3 starting values as a header.
    delta=x[:,1:,:]-x[:,:-1,:]
    for name,(T,inv) in ops.items():
        total=used=0
        # Each 128x3 window is an independent frame.
        for ix,(initial,d,ref) in enumerate(zip(x[:,0],delta,x)):
            yy=(d@T.transpose(0,2,1))&mask
            # zigzag on the signed modular difference, byte planes per axis
            zz=((yy<<1)^-(yy>>(bits-1)))&mask
            block=zz.astype(dt).view('u1').reshape(len(T),127,3,w).transpose(0,2,3,1).copy()
            lens=[Z.compress(b.tobytes()) for b in block]
            k=min(range(len(T)),key=lambda i:len(lens[i]))
            used+=int(k!=0)
            prefix=initial.astype(dt).tobytes()+(bytes([k]) if len(T)>1 else b'')
            frame=prefix+lens[k]
            total+=len(frame)
            # Decode every selected frame using only its bytes and the shared dictionary.
            start=np.frombuffer(frame,dt,count=3).astype(np.int64)
            idx=frame[3*w] if len(T)>1 else 0
            packed=np.frombuffer(dZ.decompress(frame[3*w+int(len(T)>1):]),'u1')
            vals=packed.reshape(3,w,127).transpose(2,0,1).copy().view(dt).reshape(-1,3).astype(np.int64)
            diffs=((vals>>1)^-(vals&1))@inv[idx].T
            dec=np.vstack((start,start+np.cumsum(diffs,axis=0)))&mask
            assert np.array_equal(dec,ref)
            if bits==32:
                u=dec^np.where(dec>>31,2**31,2**32-1)
                assert np.array_equal(u.astype('<u4'),arr[ix].astype('<f4').view('<u4'))
        print(name,len(T),total,used,flush=True)
        out.writerow([kind,bits,name,raw,total,len(T),used])

def main():
    with ZipFile('har.zip') as source, ZipFile(BytesIO(source.read('UCI HAR Dataset.zip'))) as ds, open('archive_results.csv','w',newline='') as f:
        out=csv.writer(f)
        out.writerow(['signal','bits','method','input_bytes','compressed_bytes','basis_count','nonidentity_windows'])
        for kind in ('total_acc','body_gyro'):
            arr=np.stack([np.loadtxt(ds.open('UCI HAR Dataset/test/Inertial Signals/'+kind+'_'+c+'_test.txt')) for c in 'xyz'],axis=-1)
            assert arr.shape==(2947,128,3)
            for bits in (16,32):
                run(arr,bits,kind,out)
                f.flush()
if __name__=='__main__':
    main()
