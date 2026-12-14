"""Reproduce the MiniLM test. Use Python 3, numpy, scipy, tokenizers.
Inputs: all-MiniLM-L6-v2 model.safetensors, tokenizer.json; STS Benchmark sts.tsv.gz.
Measures simulated weight quantisation. No integer kernel or speed-up is assumed.
"""
from pathlib import Path
import csv, gzip, hashlib, json, time
import numpy as np
from scipy.linalg import hadamard
from scipy.special import ndtr, softmax
from scipy.stats import spearmanr
from tokenizers import Tokenizer

def weights():
    with open('model.safetensors','rb') as f:
        n = int.from_bytes(f.read(8),'little')
        meta = json.loads(f.read(n))
    w = {}
    for key,v in meta.items():
        if v.get('dtype')=='F32':
            w[key]=np.asarray(np.memmap('model.safetensors','<f4','r',offset=8+n+v['data_offsets'][0],shape=tuple(v['shape'])))
    return w

def benchmark():
    with gzip.open('sts.tsv.gz','rt',encoding='utf-8') as f:
        pairs = [r for r in csv.DictReader(f, delimiter='\t',quoting=csv.QUOTE_NONE) if r['split']=='test']
    assert len(pairs)==1379
    texts = [row['sentence'+col] for row in pairs for col in ('1','2')]
    tokenizer = Tokenizer.from_file('tokenizer.json')
    tokenizer.no_padding()
    tokenizer.enable_truncation(max_length=256)
    ids=[e.ids for e in tokenizer.encode_batch(texts)]
    batches=[]
    order = np.argsort(list(map(len,ids)))
    for lo in range(0,len(ids),80):
        idx=order[lo:lo+80]
        x=np.zeros((len(idx),len(ids[idx[-1]])),np.int32)
        for j,i in enumerate(idx):
            x[j,:len(ids[i])]=ids[i]
        batches.append((idx,x))
    return batches,np.array([float(row['score']) for row in pairs])

def encode(w,ids):
    b,t=ids.shape
    def norm(x,prefix):
        y=x-x.mean(-1,keepdims=True)
        return y/np.sqrt((y*y).mean(-1,keepdims=True)+1e-12)*w[prefix+'.weight']+w[prefix+'.bias']
    x=norm(w['embeddings.word_embeddings.weight'][ids]+w['embeddings.token_type_embeddings.weight'][0]+w['embeddings.position_embeddings.weight'][:t],'embeddings.LayerNorm')
    mask=(ids==0)[:,None,None,:].astype('f')*(-1e4)
    for i in range(6):
        pref='encoder.layer.'+str(i)+'.'
        def lin(y,s):
            a=pref+s
            return ((y.reshape(-1, y.shape[2])@w[a+'.weight'].T)+w[a+'.bias']).reshape(b,t,-1)
        q,k,v=[lin(x,'attention.self.'+j).reshape(b,t,12,32).transpose(0,2,1,3) for j in ('query','key','value')]
        a=softmax((q@k.swapaxes(-1,-2))*(32**-0.5)+mask, axis=-1)
        z=(a@v).transpose(0,2,1,3).reshape(b,t,384)
        x=norm(x+lin(z,'attention.output.dense'),pref+'attention.output.LayerNorm')
        y=lin(x,'intermediate.dense')
        x=norm(x+lin(y*ndtr(y),'output.dense'),pref+'output.LayerNorm')
    x=(x*(ids!=0)[...,None]).sum(1)
    return x/np.linalg.norm(x,axis=1,keepdims=True)

def transforms():
    i=np.arange(1,4)
    r=2/np.sqrt(7)*np.sin(2*np.pi*np.outer(i,i)/7)
    h12=np.ones((12,12))
    residues={j*j%11 for j in range(1,11)}
    for row in range(11):
        for col in range(11):
            h12[row+1,col+1]=1 if (row-col)%11 in residues else -1
    mats={'raw':None, 'H128':np.kron(np.eye(3),hadamard(128)/np.sqrt(128)),
          'H384':np.kron(h12,hadamard(32))/np.sqrt(384),
          'reflect3_H128':np.kron(2/3-np.eye(3),hadamard(128)/np.sqrt(128)),
          'F7_H128':np.kron(r,hadamard(128)/np.sqrt(128))}
    for k,m in mats.items():
        if m is not None:
            assert np.max(np.abs(m@m.T-np.eye(384)))<1e-12
            mats[k]=m.astype('f')
    return mats

def simulate(w,rotation,seed):
    if seed==-1:
        return w,0.
    wq=w.copy()
    rng=np.random.default_rng(seed)
    err=power=0.
    for key,x in w.items():
        if not(key.startswith('encoder.layer.') and x.ndim==2):
            continue
        signs=rng.choice(np.array([-1,1],np.float32),size=x.shape[1])
        y=x if rotation is None else (x*signs).reshape(-1,384)@rotation.T
        groups=y.reshape(-1,64)
        scale=np.maximum(1e-15,np.max(np.abs(groups),axis=1,keepdims=True)/7)
        z=np.rint(groups/scale)*scale
        xr=z.reshape(x.shape) if rotation is None else (z.reshape(-1,384)@rotation).reshape(x.shape)*signs
        err+=np.sum((xr-x)**2,dtype=np.float64)
        power+=np.sum(x**2,dtype=np.float64)
        wq[key]=xr
    return wq,err/power

def main():
    w=weights()
    data,scores=benchmark()
    mats=transforms()
    tests=[('FP32',-1),('raw',0)]+[(s,seed) for seed in range(3) for s in mats if s!='raw']
    with open('model_results.csv','w',newline='') as f:
        out=csv.writer(f)
        out.writerow(['method','seed','relative_squared_error','spearman_STSB','mean_cosine_to_fp32'])
        for name,seed in tests:
            start=time.monotonic()
            wq,err=simulate(w,mats.get(name),seed)
            E=np.empty((2*len(scores),384),np.float32)
            for idx,ids in data:
                E[idx]=encode(wq,ids)
            if seed==-1:
                E0=E
            pred=(E[0::2]*E[1::2]).sum(1)
            rho=spearmanr(pred,scores).statistic
            row=[name,seed,float(err),float(rho),float(np.mean(np.sum(E*E0,axis=1)))]
            out.writerow(row)
            f.flush()
            print(row,round(time.monotonic()-start,1),'sec',flush=True)
if __name__=='__main__':
    main()
