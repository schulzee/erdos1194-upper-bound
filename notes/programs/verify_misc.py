# Independent checks: witnesses of capfree; Singer gap bound g <= 2 v sqrt(q)/(q+1) + 1; |D^(r)|^2 = q.
import cmath, math
from claim2 import singer
def chk(B,s,T):
    D=[b-a for a in B for b in B if b>a]
    return len(set(D))==len(D) and min(B[i+1]-B[i] for i in range(len(B)-1))>=s and all(d in D for d in range(s,T)), len(B), max(B)
print("s=6,T=27 witness:",chk([0,6,18,29,43,51,64,71,81,90,105,121],6,27))
print("s=6,T=28 witness:",chk([0,12,20,30,39,46,52,63,77,100,121,136],6,28), "(4s^2 =",4*36,")")
print("Singer sets: flat spectrum and largest gap over all unit multipliers")
for q in (2,3,5,7,11,13,17,19,23):
    v,D=singer(q)
    flat=max(abs(abs(sum(cmath.exp(2j*math.pi*r*d/v) for d in D))**2-q) for r in range(1,v))
    gmax=0
    for t in range(1,v):
        if math.gcd(t,v)!=1: continue
        E=sorted((t*d)%v for d in D)
        g=max((E[(i+1)%len(E)]-E[i])%v for i in range(len(E)))
        gmax=max(gmax,g)
    bound=2*v*math.sqrt(q)/(q+1)+1
    print(f"  q={q} v={v}: max_r ||D^(r)|^2-q| = {flat:.1e}; largest gap over multipliers = {gmax}; bound 2v sqrt(q)/(q+1)+1 = {bound:.1f}; ok {gmax<=bound}")
