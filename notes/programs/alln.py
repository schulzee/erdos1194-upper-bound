import sys, math
A=[int(x) for x in open(sys.argv[1]).read().split()]; M=int(sys.argv[2]); cps=[int(x) for x in sys.argv[3].split(',')]
a={}
for i,x in enumerate(A):
    j=i+1
    while j<len(A) and A[j]-x<=M:
        a[A[j]-x]=A[j]; j+=1
assert len(a)==M
for c in (2,3,4):
    n=max(range(2,M+1),key=lambda n:a[n]/n**c); print("max_{2<=n<=%d} a_n/n^%d = %.3f at n=%d (a_n=%d)"%(M,c,a[n]/n**c,n,a[n]))
R=0; prev=0
for n in range(1,M+1):
    R=max(R,a[n])
    if n in cps or n==M: print("R(%d)=%d  R/N^2=%.3f  log R/log N=%.3f"%(n,R,R/n**2,math.log(R)/math.log(max(n,2))))
