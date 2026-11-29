import random, itertools
from stages import block, isprime
rng=random.Random(11); n=0
for q in [p for p in range(3,400) if isprime(p)]:
    for rep in range(6):
        M=(q-1)//2 if rep<3 else rng.randrange(1,(q-1)//2+1)
        D0={d for d in range(1,M+1) if rng.random()<rng.choice([0.1,0.5,0.9])}
        for Q in (4*q-1, 4*q-1+rng.randrange(0,3*q)):
            C=block(q,M,D0,Q); D=[b-a for a,b in itertools.combinations(C,2)]
            assert len(C)==q and len(set(D))==len(D) and C[-1]<=2*q-1+Q*(q-1)
            assert {d for d in D if d<=M}=={d for d in range(1,M+1) if d not in D0}
            n+=1
print("Lemma S: %d random instances (all primes q<400, I random, Q>=4q-1): Sidon, |C|=q, range, D(C) cap [1,M]=I all exact: OK"%n)
