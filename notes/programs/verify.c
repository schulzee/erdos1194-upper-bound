// exact check: file of increasing integers; Sidon (all pairwise differences distinct, one bit per difference),
// coverage of [1,M], exact R(M) = max top of a pair with difference <= M.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); long long M=atoll(argv[2]);
  size_t cap=1<<20,n=0; int64_t*a=malloc(cap*8); long long x;
  while(fscanf(f,"%lld",&x)==1){ if(n==cap){cap*=2;a=realloc(a,cap*8);} a[n++]=x; }
  for(size_t i=1;i<n;i++) if(a[i]<=a[i-1]){printf("not increasing\n");return 1;}
  if(a[0]<1){printf("min<1\n");return 1;}
  uint64_t top=a[n-1]; size_t words=top/64+1;
  uint64_t*bs=calloc(words,8); if(!bs){printf("no memory\n");return 1;}
  uint64_t dup=0,pairs=0; int64_t R=0;
  for(size_t i=0;i<n;i++) for(size_t j=i+1;j<n;j++){
    uint64_t d=a[j]-a[i]; uint64_t m=1ULL<<(d&63);
    if(bs[d>>6]&m) dup++; else bs[d>>6]|=m; pairs++;
    if((long long)d<=M && a[j]>R) R=a[j];
  }
  long long miss=0,first=-1; for(long long d=1;d<=M;d++) if(!(bs[d>>6]>>(d&63)&1)){miss++; if(first<0) first=d;}
  long long N=M; while(N+1<=(long long)top && (bs[(N+1)>>6]>>((N+1)&63)&1)) N++;
  printf("%s: marks=%zu min=%lld max=%llu pairs=%llu duplicate_differences=%llu  missing_in_[1,%lld]=%lld  first_uncovered_difference=%lld  exact_R(%lld)=%lld  R/M^2=%.5f\n",
    argv[1],n,(long long)a[0],(unsigned long long)top,(unsigned long long)pairs,(unsigned long long)dup,M,miss,miss?first:N+1,M,(long long)R,(double)R/((double)M*M));
  return 0;
}
