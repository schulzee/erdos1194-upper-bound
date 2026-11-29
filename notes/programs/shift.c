// Independent implementation of the row-shift scheme (Section 6.3 of the note).
// Stage N (dyadic): B = history, I = [1,N] \ D(B), q = least prime > 2N,
// M = (4q+1)*mult, mult = least m with m^aden >= N^anum, Q = q*M, K = least k with k^kden >= N^knum.
// Row d in I: u = rep(-d/2 mod q), points x=u and x=u+d, y = u^2 mod q, coordinate x + M*(y + q*t_d).
// Usage: shift tag anum aden knum kden Nmax verifyMax [resumeN]
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <pthread.h>
#include <time.h>
typedef int64_t i64; typedef uint64_t u64; typedef __int128 i128;
#define NT 6
#define TARGET 30000000ULL
static i64 *A; static size_t nA, capA;
static char tag[64];
static double now(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec+1e-9*t.tv_nsec;}
static void die(const char*s){fprintf(stderr,"FATAL: %s\n",s);exit(2);}
static i64 ceil_root_pow(i64 N,int num,int den){ // least m>=1 with m^den >= N^num
  if(num==0) return 1;
  i128 rhs=1; for(int i=0;i<num;i++) rhs*=N;
  i64 m=(i64)floor(pow((double)N,(double)num/den))-2; if(m<1)m=1;
  for(;;m++){ i128 l=1; for(int i=0;i<den;i++) l*=m; if(l>=rhs) return m; }
}
static int isprime(i64 n){ if(n<2)return 0; for(i64 p=2;p*p<=n;p++) if(n%p==0) return 0; return 1; }
static u64 rs_state=0x9E3779B97F4A7C15ULL;
static u64 rnd(void){ u64 x=rs_state; x^=x<<13; x^=x>>7; x^=x<<17; return rs_state=x; }
static int cmp_i64(const void*a,const void*b){ i64 x=*(const i64*)a,y=*(const i64*)b; return x<y?-1:x>y; }

// ---------------- candidate enumeration ----------------
typedef struct { int i,j; i64 v; } Edge;
static int cmp_edge(const void*a,const void*b){ const Edge*x=a,*y=b;
  if(x->i!=y->i) return x->i<y->i?-1:1; if(x->j!=y->j) return x->j<y->j?-1:1; return x->v<y->v?-1:x->v>y->v; }
typedef struct { i64 r; int idx; } RI;
static int cmp_ri(const void*a,const void*b){ const RI*x=a,*y=b; if(x->r!=y->r) return x->r<y->r?-1:1; return x->idx<y->idx?-1:x->idx>y->idx; }
static struct {
  RI *R; size_t nR, nBase; i64 q,M,K; i64 *inv; int *byres; i64 *px; i64 *py; i64 inv2;
  volatile size_t next;
} G;
typedef struct { Edge *e; size_t ne,cap; u64 cand,hits,hitsK,samerow,ezero; u64 win[16]; } TC;
static void *cand_worker(void*arg){
  TC*t=arg; i64 q=G.q,M=G.M,K=G.K,w=2*q;
  for(;;){
    size_t s0=__sync_fetch_and_add(&G.next,256); if(s0>=G.nBase) break;
    size_t s1=s0+256; if(s1>G.nBase) s1=G.nBase;
    for(size_t s=s0;s<s1;s++){
      i64 rs=G.R[s].r; i64 ai=A[G.R[s].idx];
      for(size_t s2=s+1;s2<G.nR;s2++){
        i64 dl=G.R[s2].r-rs; if(dl>=w) break;
        i64 aj=A[G.R[s2].idx]; i64 h,e;
        if(aj>ai){h=aj-ai;e=dl;} else {h=ai-aj;e=-dl;}
        t->cand++;
        t->win[(e+2*q)*16/(4*q)]++;
        i64 em=((e%q)+q)%q; if(em==0){t->ezero++;continue;}
        if((h-e)%M!=0) die("residue mismatch");
        i64 m=(h-e)/M; i64 mq=m%q;
        i64 a=((mq*G.inv[em])%q+q-em)%q*G.inv2%q;
        int p=G.byres[a]; if(p<0) continue;
        int r=G.byres[(a+em)%q]; if(r<0) continue;
        if(G.px[r]-G.px[p]!=e) continue;
        i64 dy=G.py[r>>1]-G.py[p>>1]; i64 num=m-dy;
        if(num%q!=0) die("vertical mismatch");
        i64 v=num/q;
        if((p>>1)==(r>>1)){ if(v==0) die("old difference equals a missing label"); t->samerow++; continue; }
        t->hits++;
        if(v>-K&&v<K){
          t->hitsK++;
          if(t->ne==t->cap){t->cap=t->cap?2*t->cap:1024;t->e=realloc(t->e,t->cap*sizeof(Edge));}
          Edge E; int rp=p>>1, rr=r>>1;
          if(rr>rp){E.i=rp;E.j=rr;E.v=v;} else {E.i=rr;E.j=rp;E.v=-v;}
          t->e[t->ne++]=E;
        }
      }
    }
  }
  return 0;
}
// ---------------- residue histogram over all old pairs ----------------
static struct { i64 *res; i64 M; volatile size_t next; int sampled; u64 nsamp; } H;
typedef struct { u64 bin[64]; u64 seed; } TH;
static void *hist_worker(void*arg){
  TH*t=arg; double sc=64.0/(double)H.M; i64 M=H.M;
  if(H.sampled){
    u64 x=t->seed;
    for(u64 k=0;k<H.nsamp;k++){
      x^=x<<13;x^=x>>7;x^=x<<17; size_t i=(x>>11)%nA; x^=x<<13;x^=x>>7;x^=x<<17; size_t j=(x>>11)%nA;
      if(i==j) continue; if(i>j){size_t z=i;i=j;j=z;}
      i64 d=H.res[j]-H.res[i]; if(d<0)d+=M; int b=(int)(d*sc); if(b>63)b=63; t->bin[b]++;
    }
    return 0;
  }
  for(;;){
    size_t i0=__sync_fetch_and_add(&H.next,64); if(i0>=nA) break;
    size_t i1=i0+64; if(i1>nA)i1=nA;
    for(size_t i=i0;i<i1;i++){ i64 ri=H.res[i];
      for(size_t j=i+1;j<nA;j++){ i64 d=H.res[j]-ri; if(d<0)d+=M; int b=(int)(d*sc); if(b>63)b=63; t->bin[b]++; } }
  }
  return 0;
}
// ---------------- exact Sidon verification ----------------
static struct { i64 *bnd; size_t nb; } V;
typedef struct { int k; u64 count,dups; } TV;
static void radix(u64*a,u64*b,size_t n,int bits){
  int passes=(bits+10)/11; if(passes<1)passes=1; u64*src=a,*dst=b;
  size_t *cnt=malloc(2048*sizeof(size_t));
  for(int p=0;p<passes;p++){
    int sh=11*p; memset(cnt,0,2048*sizeof(size_t));
    for(size_t i=0;i<n;i++) cnt[(src[i]>>sh)&2047]++;
    size_t s=0; for(int c=0;c<2048;c++){size_t x=cnt[c];cnt[c]=s;s+=x;}
    for(size_t i=0;i<n;i++) dst[cnt[(src[i]>>sh)&2047]++]=src[i];
    u64*z=src;src=dst;dst=z;
  }
  if(src!=a) memcpy(a,src,n*sizeof(u64));
  free(cnt);
}
static void *ver_worker(void*arg){
  TV*t=arg; size_t b0=(size_t)t->k*V.nb/NT, b1=(size_t)(t->k+1)*V.nb/NT; if(b0>=b1) return 0;
  uint32_t *lp=malloc(nA*sizeof(uint32_t)); size_t cap=0; u64 *buf=0,*tmp=0;
  i64 lo=V.bnd[b0];
  for(size_t i=0;i<nA;i++){ size_t l=i+1,r=nA; i64 tg=A[i]+lo; while(l<r){size_t m=(l+r)/2; if(A[m]<tg) l=m+1; else r=m;} lp[i]=(uint32_t)l; }
  for(size_t b=b0;b<b1;b++){
    i64 blo=V.bnd[b], bhi=V.bnd[b+1]; size_t n=0;
    for(size_t i=0;i<nA;i++){ size_t j=lp[i]; i64 ai=A[i];
      while(j<nA && A[j]-ai<bhi){ if(n==cap){cap=cap?cap+cap/2:1<<20;buf=realloc(buf,cap*8);tmp=realloc(tmp,cap*8);if(!buf||!tmp)die("oom");} buf[n++]=(u64)(A[j]-ai-blo); j++; }
      lp[i]=(uint32_t)j; }
    if(n>1){ u64 range=(u64)(bhi-blo); int bits=0; while(bits<64 && (range>>bits)) bits++;
      radix(buf,tmp,n,bits);
      for(size_t i=1;i<n;i++) if(buf[i]==buf[i-1]) t->dups++; }
    t->count+=n;
  }
  free(lp);free(buf);free(tmp); return 0;
}
static int verify(i64 N, u64 *dups_out){
  size_t n=nA; u64 pairs=(u64)n*(n-1)/2;
  // coverage of [1,N]
  unsigned char *cov=calloc(N+1,1); u64 smalldup=0;
  for(size_t i=0;i<n;i++) for(size_t j=i+1;j<n && A[j]-A[i]<=N;j++){ if(cov[A[j]-A[i]]) smalldup++; cov[A[j]-A[i]]=1; }
  int covered=1; for(i64 d=1;d<=N;d++) if(!cov[d]) covered=0; free(cov);
  size_t nb=pairs/TARGET+1; V.nb=nb; V.bnd=malloc((nb+1)*sizeof(i64));
  V.bnd[0]=1; V.bnd[nb]=A[n-1]-A[0]+1;
  if(nb>1){ size_t S=400*nb; if(S<200000)S=200000; i64*smp=malloc(S*sizeof(i64));
    for(size_t k=0;k<S;k++){ size_t i,j; do{i=(rnd()>>11)%n;j=(rnd()>>11)%n;}while(i==j); i64 d=A[i]-A[j]; smp[k]=d<0?-d:d; }
    qsort(smp,S,sizeof(i64),cmp_i64);
    for(size_t k=1;k<nb;k++) V.bnd[k]=smp[(size_t)((double)k*S/nb)];
    free(smp); }
  pthread_t th[NT]; TV tv[NT]; memset(tv,0,sizeof tv);
  for(int k=0;k<NT;k++){tv[k].k=k;pthread_create(&th[k],0,ver_worker,&tv[k]);}
  u64 cnt=0,dups=smalldup; for(int k=0;k<NT;k++){pthread_join(th[k],0);cnt+=tv[k].count;dups+=tv[k].dups;}
  free(V.bnd);
  if(cnt!=pairs){fprintf(stderr,"count %llu vs pairs %llu\n",(unsigned long long)cnt,(unsigned long long)pairs);die("pair count mismatch in verification");}
  *dups_out=dups; return covered;
}
// ---------------- heap for degeneracy ----------------
typedef struct { int deg, idx; } HE;
static HE *heap; static size_t hn,hcap;
static int hless(HE a,HE b){ return a.deg<b.deg||(a.deg==b.deg&&a.idx<b.idx); }
static void hpush(HE x){ if(hn==hcap){hcap=hcap?2*hcap:1024;heap=realloc(heap,hcap*sizeof(HE));} size_t i=hn++; heap[i]=x;
  while(i>0){size_t p=(i-1)/2; if(hless(heap[i],heap[p])){HE z=heap[i];heap[i]=heap[p];heap[p]=z;i=p;} else break;} }
static HE hpop(void){ HE top=heap[0]; heap[0]=heap[--hn]; size_t i=0;
  for(;;){size_t l=2*i+1,r=l+1,m=i; if(l<hn&&hless(heap[l],heap[m]))m=l; if(r<hn&&hless(heap[r],heap[m]))m=r; if(m==i)break; HE z=heap[i];heap[i]=heap[m];heap[m]=z;i=m;}
  return top; }

int main(int argc,char**argv){
  if(argc<8){fprintf(stderr,"usage: shift tag anum aden knum kden Nmax verifyMax [resumeN]\n");return 1;}
  strncpy(tag,argv[1],60); int anum=atoi(argv[2]),aden=atoi(argv[3]),knum=atoi(argv[4]),kden=atoi(argv[5]);
  i64 Nmax=atoll(argv[6]), vmax=atoll(argv[7]); i64 resumeN=argc>8?atoll(argv[8]):0;
  capA=1<<16; A=malloc(capA*sizeof(i64)); A[0]=1; nA=1; i64 Nstart=2; char fn[256];
  if(resumeN){ snprintf(fn,256,"marks_%s_%lld.bin",tag,(long long)resumeN); FILE*f=fopen(fn,"rb"); if(!f)die("no resume file");
    fseek(f,0,SEEK_END); long sz=ftell(f); fseek(f,0,SEEK_SET); nA=sz/8; capA=nA+16; A=realloc(A,capA*8); if(fread(A,8,nA,f)!=nA)die("read"); fclose(f); Nstart=2*resumeN; }
  snprintf(fn,256,"results_%s.tsv",tag); FILE*out=fopen(fn,resumeN?"a":"w");
  if(!resumeN) fprintf(out,"N\tq\tmult\tM\tK\ttargets\told_marks\told_pairs\tcandidates\twin_ratio\thits\thits_model\thitsK\tsamerow\tW\tW_over_t\tmaxdeg\tdegeneracy\tcolours\tmax_excluded\tmarks\tmax\tmax_over_N^kexp\tmax_over_N3\tsidon\tcovers\tverified\tsec\n");
  snprintf(fn,256,"hist_%s.tsv",tag); FILE*hout=fopen(fn,resumeN?"a":"w");
  for(i64 N=Nstart;N<=Nmax;N*=2){
    double t0=now();
    // missing labels
    unsigned char *cov=calloc(N+1,1);
    for(size_t i=0;i<nA;i++) for(size_t j=i+1;j<nA && A[j]-A[i]<=N;j++) cov[A[j]-A[i]]=1;
    int t=0; for(i64 d=1;d<=N;d++) if(!cov[d]) t++;
    i64 *I=malloc((t+1)*sizeof(i64)); t=0; for(i64 d=1;d<=N;d++) if(!cov[d]) I[t++]=d; free(cov);
    i64 q=2*N+1; while(!isprime(q)) q++;
    i64 mult=ceil_root_pow(N,anum,aden); i64 M=(4*q+1)*mult; i64 K=ceil_root_pow(N,knum,kden);
    i64 inv2=(q+1)/2;
    // block base points
    i64 *px=malloc(2*(size_t)(t+1)*sizeof(i64)), *py=malloc((size_t)(t+1)*sizeof(i64)); int *byres=malloc(q*sizeof(int));
    for(i64 a=0;a<q;a++) byres[a]=-1;
    for(int k=0;k<t;k++){ i64 d=I[k]; i64 u=(q-(d%q)*inv2%q)%q; px[2*k]=u; px[2*k+1]=u+d; py[k]=u*u%q;
      if(byres[u]>=0||byres[(u+d)%q]>=0) die("residue clash"); byres[u]=2*k; byres[(u+d)%q]=2*k+1; }
    i64 *inv=malloc(q*sizeof(i64)); inv[0]=0; inv[1]=1; for(i64 a=2;a<q;a++) inv[a]=(q-(q/a)*inv[q%a]%q)%q;
    // residues of old marks
    size_t n=nA; u64 pairs=(u64)n*(n-1)/2;
    RI *R=malloc(2*n*sizeof(RI)); for(size_t i=0;i<n;i++){R[i].r=A[i]%M;R[i].idx=(int)i;}
    qsort(R,n,sizeof(RI),cmp_ri); size_t nR=n; for(size_t i=0;i<n&&R[i].r<2*q;i++){R[nR].r=R[i].r+M;R[nR].idx=R[i].idx;nR++;}
    G.R=R;G.nR=nR;G.nBase=n;G.q=q;G.M=M;G.K=K;G.inv=inv;G.byres=byres;G.px=px;G.py=py;G.inv2=inv2;G.next=0;
    pthread_t th[NT]; TC tc[NT]; memset(tc,0,sizeof tc);
    for(int k=0;k<NT;k++) pthread_create(&th[k],0,cand_worker,&tc[k]);
    u64 cand=0,hits=0,hitsK=0,samerow=0,win[16]={0}; size_t ne=0;
    for(int k=0;k<NT;k++){pthread_join(th[k],0);cand+=tc[k].cand;hits+=tc[k].hits;hitsK+=tc[k].hitsK;samerow+=tc[k].samerow;ne+=tc[k].ne;for(int b=0;b<16;b++)win[b]+=tc[k].win[b];}
    Edge *E=malloc((ne+1)*sizeof(Edge)); ne=0; for(int k=0;k<NT;k++){memcpy(E+ne,tc[k].e,tc[k].ne*sizeof(Edge));ne+=tc[k].ne;free(tc[k].e);}
    qsort(E,ne,sizeof(Edge),cmp_edge); size_t W=0; for(size_t i=0;i<ne;i++) if(i==0||cmp_edge(&E[i],&E[i-1])!=0) E[W++]=E[i];
    free(R);
    // residue histogram over all old pairs
    i64 *res=malloc(n*sizeof(i64)); for(size_t i=0;i<n;i++) res[i]=A[i]%M;
    H.res=res;H.M=M;H.next=0;H.sampled=pairs>40000000000ULL;H.nsamp=500000000ULL;
    TH thh[NT]; memset(thh,0,sizeof thh); u64 hb[64]={0},htot=0;
    if(n>1){ for(int k=0;k<NT;k++){thh[k].seed=0x1234567ULL*(k+1)+N;pthread_create(&th[k],0,hist_worker,&thh[k]);}
      for(int k=0;k<NT;k++){pthread_join(th[k],0);for(int b=0;b<64;b++){hb[b]+=thh[k].bin[b];htot+=thh[k].bin[b];}} }
    free(res);
    fprintf(hout,"N=%lld M=%lld q=%lld pairs=%llu hist_total=%llu sampled=%d\nhist64(all old h mod M, relative to uniform):",(long long)N,(long long)M,(long long)q,(unsigned long long)pairs,(unsigned long long)htot,H.sampled);
    double hmin=1e9,hmax=0,chi=0; for(int b=0;b<64;b++){double r=htot?hb[b]*64.0/htot:0; if(r<hmin)hmin=r; if(r>hmax)hmax=r; double ex=htot/64.0; if(htot) chi+=(hb[b]-ex)*(hb[b]-ex)/ex; fprintf(hout," %.4f",r);}
    fprintf(hout,"\nmin=%.4f max=%.4f chi2(63)=%.1f\nwindow16 (e from -2q to 2q, relative to uniform):",hmin,hmax,chi);
    for(int b=0;b<16;b++) fprintf(hout," %.4f",cand?win[b]*16.0/cand:0.0);
    double winratio=pairs?(double)cand/((double)pairs*(4.0*q-1)/M):0;
    fprintf(hout,"\ncandidates=%llu uniform_expectation=%.1f ratio=%.4f\n\n",(unsigned long long)cand,(double)pairs*(4.0*q-1)/M,winratio); fflush(hout);
    double nn=2.0*t; double hits_model=(double)pairs*nn*(nn-1)/((double)q*(double)M);
    // adjacency
    int *deg=calloc(t+1,sizeof(int)); for(size_t i=0;i<W;i++){deg[E[i].i]++;deg[E[i].j]++;}
    size_t *off=malloc((t+2)*sizeof(size_t)); off[0]=0; for(int k=0;k<t;k++) off[k+1]=off[k]+deg[k];
    int *adjn=malloc((2*W+1)*sizeof(int)); i64 *adjv=malloc((2*W+1)*sizeof(i64)); size_t *fill=malloc((t+1)*sizeof(size_t)); for(int k=0;k<t;k++) fill[k]=off[k];
    for(size_t i=0;i<W;i++){ adjn[fill[E[i].j]]=E[i].i; adjv[fill[E[i].j]++]=E[i].v; adjn[fill[E[i].i]]=E[i].j; adjv[fill[E[i].i]++]=-E[i].v; }
    int maxdeg=0; for(int k=0;k<t;k++) if(deg[k]>maxdeg) maxdeg=deg[k];
    // degeneracy: remove minimum weighted degree, ties by smaller d
    int *cur=malloc((t+1)*sizeof(int)); char *gone=calloc(t+1,1); int *order=malloc((t+1)*sizeof(int)); hn=0;
    for(int k=0;k<t;k++){cur[k]=deg[k];HE x={deg[k],k};hpush(x);}
    int degen=0,no=0;
    while(hn){ HE x=hpop(); if(gone[x.idx]||cur[x.idx]!=x.deg) continue; gone[x.idx]=1; order[no++]=x.idx; if(x.deg>degen)degen=x.deg;
      for(size_t a=off[x.idx];a<off[x.idx+1];a++){int w=adjn[a]; if(!gone[w]){cur[w]--;HE y={cur[w],w};hpush(y);}} }
    if(no!=t) die("removal order incomplete");
    // greedy colouring in reverse removal order, least admissible shift
    i64 *col=malloc((t+1)*sizeof(i64)); for(int k=0;k<t;k++) col[k]=-1;
    int *stamp=calloc(K+1,sizeof(int)); i64 maxcol=-1; int maxexcl=0; int fail=0;
    for(int z=t-1;z>=0;z--){ int u=order[z]; int ex=0;
      for(size_t a=off[u];a<off[u+1];a++){int w=adjn[a]; if(col[w]>=0){ i64 c=col[w]+adjv[a]; if(c>=0&&c<K&&stamp[c]!=z+1){stamp[c]=z+1;ex++;} } }
      if(ex>maxexcl)maxexcl=ex;
      i64 c=0; while(c<K&&stamp[c]==z+1)c++; if(c>=K){fail=1;break;} col[u]=c; if(c>maxcol)maxcol=c; }
    if(fail){ fprintf(out,"%lld\tGREEDY FAILED: degeneracy=%d K=%lld W=%zu targets=%d\n",(long long)N,degen,(long long)K,W,t); fflush(out); die("greedy colouring failed"); }
    // direct check of every recorded constraint
    for(size_t i=0;i<W;i++) if(col[E[i].j]-col[E[i].i]==E[i].v) die("constraint violated");
    // build block
    i64 X=A[nA-1]; i64 L=0; i64 *C=malloc(2*(size_t)(t+1)*sizeof(i64));
    for(int k=0;k<t;k++){ i64 base=M*(py[k]+q*col[k]); C[2*k]=px[2*k]+base; C[2*k+1]=px[2*k+1]+base; if(C[2*k+1]>L)L=C[2*k+1]; }
    qsort(C,2*(size_t)t,sizeof(i64),cmp_i64);
    i64 P=X+(X>L?X:L)+1; if(t==0)P=0;
    if(nA+2*(size_t)t>capA){capA=2*(nA+2*(size_t)t);A=realloc(A,capA*sizeof(i64));}
    for(int k=0;k<2*t;k++) A[nA++]=P+C[k];
    u64 dups=0; int covers=-1, verified=0;
    if(N<=vmax){ covers=verify(N,&dups); verified=1; }
    i64 mx=A[nA-1]; double kexp=1.0+1.0+(double)anum/aden+(double)knum/kden;
    fprintf(out,"%lld\t%lld\t%lld\t%lld\t%lld\t%d\t%zu\t%llu\t%llu\t%.4f\t%llu\t%.1f\t%llu\t%llu\t%zu\t%.4f\t%d\t%d\t%lld\t%d\t%zu\t%lld\t%.4f\t%.6g\t%s\t%s\t%d\t%.1f\n",
      (long long)N,(long long)q,(long long)mult,(long long)M,(long long)K,t,n,(unsigned long long)pairs,(unsigned long long)cand,winratio,
      (unsigned long long)hits,hits_model,(unsigned long long)hitsK,(unsigned long long)samerow,W,t?(double)W/t:0.0,maxdeg,degen,(long long)(maxcol+1),maxexcl,
      nA,(long long)mx,(double)mx/pow((double)N,kexp),(double)mx/pow((double)N,3.0),verified?(dups==0?"yes":"NO"):"-",verified?(covers?"yes":"NO"):"-",verified,now()-t0);
    fflush(out);
    snprintf(fn,256,"marks_%s_%lld.bin",tag,(long long)N); FILE*f=fopen(fn,"wb"); fwrite(A,8,nA,f); fclose(f);
    // colour distribution
    snprintf(fn,256,"colours_%s.tsv",tag); FILE*cf=fopen(fn,N==2?"w":"a"); u64 *cc=calloc(K+1,sizeof(u64)); for(int k=0;k<t;k++)cc[col[k]]++;
    fprintf(cf,"N=%lld K=%lld:",(long long)N,(long long)K); for(i64 c=0;c<=maxcol;c++)fprintf(cf," %llu",(unsigned long long)cc[c]); fprintf(cf,"\n"); fclose(cf); free(cc);
    if(verified&&(dups||!covers)) die("verification failed");
    free(I);free(px);free(py);free(byres);free(inv);free(E);free(deg);free(off);free(adjn);free(adjv);free(fill);free(cur);free(gone);free(order);free(col);free(stamp);free(C);
  }
  fclose(out);fclose(hout); return 0;
}
