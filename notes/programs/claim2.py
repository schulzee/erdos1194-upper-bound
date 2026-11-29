# Claim 2: mark bound. Identities on rulers and the explicit bound.
from fractions import Fraction as Fr
from math import comb, isqrt
def r_of(B):
    r={}
    for a in B:
        for b in B: r[b-a]=r.get(b-a,0)+1
    return r
def identities(B,N,name):
    B=sorted(B); k=len(B); r=r_of(B)
    assert all(r.get(d,0)==1 for d in range(1,N+1)), name
    h=(N+1)//2
    lo,hi=min(B)-3*h,max(B)+3*h
    F={x:sum(1 for b in B if 0<=x-b<=h-1) for x in range(lo-40*h,hi+40*h)}
    def C(j): return sum(F[x]*F.get(x+j*h,0) for x in F)
    J=(max(B)-min(B))//h+3
    Cs=[C(j) for j in range(0,J+1)]
    tot=Cs[0]+2*sum(Cs[1:])
    ok0 = Cs[0]==h*h+(k-1)*h; ok1 = Cs[1]==h*h; oks = tot==h*k*k
    tel = all(Cs[0]-Cs[j] <= j*j*(Cs[0]-Cs[1]) for j in range(J+1))
    # via r and K
    K=lambda d: max(0,h-abs(d))
    ok2 = all(Cs[j]==sum(m*K(d-j*h) for d,m in r.items()) for j in range(J+1))
    print(f" {name}: k={k} N={N} h={h} C0={Cs[0]} C1={Cs[1]} sumC={tot} hk^2={h*k*k} | C0 ok {ok0}, C1 ok {ok1}, sum ok {oks}, C_j=sum r K ok {ok2}, telescoping ok {tel}, necessary ineq ok {necessary(k,N)}")
    assert ok0 and ok1 and oks and tel and ok2 and necessary(k,N)
def necessary(k,N):
    # k^2 >= sum_{|j|<=J} max(0, h+(k-1)(1-j^2)) for all J  (h=floor((N+1)/2))
    h=(N+1)//2; s=0; j=0
    while True:
        t=h+(k-1)*(1-j*j)
        if t<=0: break
        s+= t if j==0 else 2*t
        j+=1
    return k*k>=s
def kmin(N):
    k=2
    while not necessary(k,N) : k+=1
    return k
def singer(q):
    # perfect difference set mod v=q^2+q+1 (q prime) by brute-force search over cubic recurrences
    v=q*q+q+1
    import itertools
    for c in itertools.product(range(q),repeat=3):
        if c[2]==0: continue
        # sequence s_{n+3}=c0 s_{n+2}+c1 s_{n+1}+c2 s_n over F_q ; zeros of period q^3-1 give D mod v
        s=[0,0,1]; per=q**3-1
        st=(0,0,1); seq=[]
        x=st
        for n in range(per):
            seq.append(x[0]); x=(x[1],x[2],(c[0]*x[2]+c[1]*x[1]+c[2]*x[0])%q)
        if x!=st or any(tuple(seq[i:i+3])==st for i in range(1,per-2) ) : continue
        D=sorted(set(n%v for n in range(per) if seq[n]==0))
        if len(D)!=q+1: continue
        dd=set((a-b)%v for a in D for b in D if a!=b)
        if len(dd)==v-1: return v,D
    raise Exception
def best_lift(v,D):
    D=sorted(D); n=len(D); gaps=[((D[(i+1)%n]-D[i])%v,i) for i in range(n)]
    g,i=max(gaps); start=D[(i+1)%n]
    return sorted((d-start)%v for d in D), g
if __name__=="__main__":
    print("Identities (C0=h^2+(k-1)h, C1=h^2, sum_j C_j=hk^2, telescoping) on rulers:")
    table={ 1:(0,1), 3:(0,1,3), 6:(0,1,4,6), 9:(0,2,7,8,11), 13:(0,1,4,10,12,17), 15:(0,1,7,9,12,22,26), 18:(0,5,7,13,16,17,31), 21:(0,4,5,17,19,25,28,35)}
    identities((0,1,3,7,12),7,"Astra example {0,1,3,7,12}")
    for N,B in table.items(): identities(B,N,f"briefing table N={N}")
    for q in (2,3,5,7,11,13,17,19,23):
        v,D=singer(q); L,g=best_lift(v,D)
        r=r_of(L); N=0
        while r.get(N+1,0)==1: N+=1
        assert N==g-1
        identities(L,N,f"Singer lift q={q} v={v} (largest gap {g})")
    print("Explicit bound: least k allowed by the inequality, and length bound C(k,2):")
    Ltab={1:1,3:3,6:6,9:11,13:17,15:26,18:31,21:35,45:85}
    for N in [1,3,6,9,13,15,18,21,45,100,10**3,10**4,10**5,10**6,10**8]:
        k=kmin(N)
        print(f"  N={N}: k_min(method)={k}  ratio k/N^0.6={k/N**0.6:.4f}  C(k,2)={comb(k,2)}  trivial sqrt(2N)~{(2*N)**0.5:.1f}  L_N(table)={Ltab.get(N,'-')}  0.740*N^0.6={0.7402*N**0.6:.1f}")
