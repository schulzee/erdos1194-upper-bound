# Claim 3: capacity bound. Identities on the archived witnesses; explicit finite bound of the method.
import sys
def tent(h): return [h-abs(2*x-h) for x in range(h+1)]   # integer tent = h * w(x), support [0,h]
def autocorr(w):
    n=len(w); return [sum(w[x]*w[x+t] for x in range(n-t)) for t in range(n)]  # K(t), t>=0
def identities(B,s,T,name):
    B=sorted(B); k=len(B)
    r={}
    for a in B:
        for b in B: r[b-a]=r.get(b-a,0)+1
    assert all(r.get(d,0)==0 for d in range(1,s)) and all(r.get(d,0)==1 for d in range(s,T)), name
    h=T//4; d=2*h; w=tent(h); W=sum(w); K=autocorr(w); Kf=lambda t: K[abs(t)] if abs(t)<len(K) else 0
    F={}
    for b in B:
        for x in range(h+1): F[b+x]=F.get(b+x,0)+w[x]
    C=lambda j: sum(v*F.get(x+j*d,0) for x,v in F.items())
    J=(B[-1]-B[0])//d+2
    Cs=[C(j) for j in range(J+1)]
    exact=(k-2*s+1)*K[0]+2*sum(K[0]-Kf(t) for t in range(1,s))
    ok1= Cs[1]==W*W if h>=s else None
    ok0= Cs[0]-W*W==exact
    tel=all(Cs[0]-Cs[j]<=j*j*(Cs[0]-Cs[1]) for j in range(J+1))
    tot=Cs[0]+2*sum(Cs[1:])
    print(f" {name}: k={k} s={s} T={T} h={h}: C1==W^2 {ok1}; C0-W^2==(k-2s+1)K(0)+2sum(K(0)-K(t)) {ok0}; telescoping {tel}; sumC={tot} <= k^2 K(0)={k*k*K[0]} {tot<=k*k*K[0]}; K(0)-K(t)<=2t^2(h+1) (scaled) {all(K[0]-Kf(t)<=2*t*t*(h+1) for t in range(1,s))}")
    assert ok0 and tel and tot<=k*k*K[0] and ok1 is not False

def excluded(s,T,h,d,kmax=None):
    """True if the method (tent of support [0,h], step d) excludes every k<=2s. Needs d-(h-2)>=s, d+(h-2)<=T-1."""
    w=tent(h); W=sum(w); K=autocorr(w); n=len(K)
    lo=h-2  # K(t)=0 for |t|>=h-1  (w(0)=w(h)=0)
    assert all(K[t]==0 for t in range(h-1,n))
    if not (d-lo>=s and d+lo<=T-1 and lo<=T-1): return False
    # M = max_delta sum_j K(delta-jd)
    Kf=lambda t: K[abs(t)] if abs(t)<n else 0
    M=max(sum(Kf(dl-j*d) for j in range(-(2*h)//d-2,(2*h)//d+3)) for dl in range(d))
    S1=sum(K[t] for t in range(1,min(s,n)))
    for k in range(2,(kmax or 2*s)+1):
        D=(k-1)*K[0]-2*S1
        if D<0: continue             # k impossible (C0>=C1 violated)
        tot=0; j=0
        while True:
            t=W*W+D*(1-j*j)
            if t<=0: break
            tot+= t if j==0 else 2*t
            j+=1
            if tot>k*k*M: break
        if tot<=k*k*M: return False   # this k is not excluded
    return True
def bound(s,mode):
    """largest T not excluded, scanning T upward; mode 'astra': h=floor(T/4), d=2h; mode 'wide': all h, d admissible (sampled)."""
    T=2*s
    while True:
        T+=1
        if mode=='astra':
            h=T//4; ex = h>=3 and excluded(s,T,h,2*h)
        else:
            ex=False
            for h in range(3,(T-s)//2+3):
                for d in sorted(set([max(h-2+s, (T-1+s)//2), T-1-(h-2), h-2+s])):
                    if excluded(s,T,h,d): ex=True; break
                if ex: break
        if ex: return T-1
if __name__=="__main__":
    print("Identities on the archived witnesses:")
    identities([0,5,8,14,18,25],3,12,"T(3)=12")
    identities([0,6,14,23,27,34,39,49],4,18,"T(4)=18")
    identities([0,10,16,21,28,36,45,58,77,91],5,23,"T(5)=23")
    print("Explicit finite bound of the method (largest T not excluded; T(s) <= this):")
    print("   s | Astra's parameters (h=floor(T/4), d=2h) | ratio/s^1.4 | wide tent (all h, 3 steps d) | ratio/s^1.4")
    for s in [3,4,5,6,8,10]:
        a=bound(s,'astra'); b=bound(s,'wide')
        print(f"  {s:3d} | {a:6d} | {a/s**1.4:6.3f} | {b} | {b/s**1.4 if b else float('nan'):6.3f}",flush=True)
