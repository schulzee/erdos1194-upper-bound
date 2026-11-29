// Mechanism 4: exact UNRESTRICTED capacity. Is there a family of s-separated Sidon components (adjacent gaps in [s,T-1]),
// pairwise disjoint internal difference sets, total marks <= M, covering every target in [s,T)?  No span cap at all.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int s,T,M; static char used[4096]; static int pos[64], cstart, nm; static int uncovered; static unsigned long long nodes;
static int comp_id[64], ncomp; static int best_found;
static int cntbelow[64]; // cntbelow[j] = # uncovered targets in [s, min(j*s,T))
static int jmax;
static int prune(int m){ // m marks left
  if(uncovered> m*((T-1)/s)) return 1;
  for(int j=2;j<=jmax;j++) if(cntbelow[j]>(j-1)*m) return 1;
  return 0; }
static void cov(int d,int sign){ if(d>=s&&d<T){ uncovered-=sign; for(int j=2;j<=jmax;j++) if(d<j*s) cntbelow[j]-=sign; } }
static int dfs(void){
  nodes++;
  if(uncovered==0) return 1;
  int m=M-nm; if(m==0) return 0;
  if(prune(m)) return 0;
  // extend current component
  int last=pos[nm-1];
  for(int g=s;g<T;g++){ int z=last+g, ok=1;
    for(int i=cstart;i<nm;i++) if(used[z-pos[i]]){ok=0;break;}
    if(!ok) continue;
    for(int i=cstart;i<nm;i++){ used[z-pos[i]]=1; cov(z-pos[i],1);} 
    pos[nm]=z; nm++;
    if(dfs()) return 1;
    nm--; for(int i=cstart;i<nm;i++){ used[z-pos[i]]=0; cov(z-pos[i],-1);} }
  // cut: start a new component (only if the current one has >=2 marks and >=2 marks remain)
  if(nm-cstart>=2 && m>=2){ int oc=cstart; cstart=nm; pos[nm]=0; nm++; ncomp++;
    if(dfs()) return 1;
    nm--; cstart=oc; ncomp--; }
  return 0; }
int main(int argc,char**argv){ s=atoi(argv[1]); T=atoi(argv[2]); M=argc>3?atoi(argv[3]):2*s;
  jmax=(T-1)/s+1; if(jmax>60) jmax=60; uncovered=T-s; for(int j=2;j<=jmax;j++){ int hi=j*s<T?j*s:T; cntbelow[j]=hi-s; }
  pos[0]=0; nm=1; cstart=0; ncomp=1;
  int r=dfs();
  printf("s=%d T=%d marks<=%d unrestricted: %s  (nodes %llu)",s,T,M,r?"FEASIBLE":"INFEASIBLE (exhaustive)",nodes);
  if(r){ printf("  witness components:"); int c=0; for(int i=0;i<nm;i++){ if(pos[i]==0) printf(" |"); printf(" %d",pos[i]); } }
  printf("\n"); return 0; }
