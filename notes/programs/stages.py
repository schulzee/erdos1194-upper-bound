#!/usr/bin/env python3
"""P1 stages with parabola (selective-difference) blocks.
usage: stages.py MODE NSTAGES [outprefix]   MODE = far | compact
Stage: old Sidon B in [1,X]; prime q >= 2X+1, M=(q-1)/2 >= X;
block C = {X_x + Q*(x^2 mod q)} with D(C) cap [1,M] = [1,M] minus D(B).
far:     Q=4q-1,       P = X+max(C)+1   (far-block lemma)
compact: Q=6q+X-2,     P = 2q+X         (residue separation mod Q)
"""
import sys, itertools
def isprime(n):
    if n<2: return False
    if n%2==0: return n==2
    i=3
    while i*i<=n:
        if n%i==0: return False
        i+=2
    return True
def block(q,M,D0,Q):
    """Sidon set C, |C|=q, D(C) cap [1,M] = [1,M] minus D0.  needs q>=2M+1, Q>=4q-1"""
    assert q>=2*M+1 and Q>=4*q-1
    lift=[0]*q
    for d in range(1,M+1):
        want = d not in D0
        if d%2==1:
            u=(d+q)//2; w=q-u          # u-w = d
            if not want: lift[w]=1      # distance q-d > M
        else:
            u=d//2; w=q-u              # w-u = q-d > M
            if want: lift[u]=1         # u+q-w = d
    return sorted(x+q*lift[x]+Q*(x*x%q) for x in range(q))
def diffs(A):
    return [b-a for a,b in itertools.combinations(A,2)]
def run(mode,nst,prefix=None,q1=3):
    B=[1]; rows=[]
    for j in range(1,nst+1):
        X=B[-1]
        q=max(q1,2*X+1) if j==1 else 2*X+1
        while not isprime(q): q+=1
        M=(q-1)//2
        if len(B)<3000:
            DB=diffs(B); D0=set(DB); assert len(D0)==len(DB), "old set not Sidon"
        else: raise SystemExit("old set too large for python")
        assert max(D0,default=0)<=M
        if mode=='far':
            Q=4*q-1; C=block(q,M,D0,Q); P=X+max(X,C[-1])+1
        else:
            Q=6*q+X-2; C=block(q,M,D0,Q); P=2*q+X
        Bn=B+[P+c for c in C]
        assert Bn==sorted(Bn)
        top=Bn[-1]
        rows.append((j,X,len(D0),q,M,Q,P,len(Bn),top,top/M**2,top/q**2))
        print("stage %d: X_old=%d K=%d q=%d N=M=%d Q=%d P=%d |B|=%d top=R<=%d  top/N^2=%.4f top/q^2=%.4f"%rows[-1],flush=True)
        if len(Bn)<=4000:
            D=diffs(Bn); S=set(D)
            ok=len(S)==len(D); cov=all(d in S for d in range(1,M+1))
            # exact R(M): max over d<=M of the top of the pair
            R=0
            for a,b in itertools.combinations(Bn,2):
                if b-a<=M and b>R: R=b
            print("   exact check: Sidon=%s  [1,%d] covered=%s  exact R(%d)=%d  R/N^2=%.4f"%(ok,M,cov,M,R,R/M**2),flush=True)
            assert ok and cov
        if prefix:
            with open("%s_stage%d.txt"%(prefix,j),"w") as f:
                f.write("\n".join(map(str,Bn))+"\n")
        B=Bn
    return rows
if __name__=="__main__":
    mode=sys.argv[1]; nst=int(sys.argv[2]); prefix=sys.argv[3] if len(sys.argv)>3 else None
    q1=int(sys.argv[4]) if len(sys.argv)>4 else 3
    run(mode,nst,prefix,q1)
