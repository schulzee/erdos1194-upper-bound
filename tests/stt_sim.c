// Simulation of the rounds of the proof of the Star Transversal Theorem (paper, Appendix A, section A.5).
// Written by the AI agent that wrote the proof. Nothing here is a proof.
// Compile: cc -O2 -o stt_sim stt_sim.c -lm
// Random star system: n classes, ell candidates each; random conflicts of size 2 and 4
// on candidates of distinct classes. One round = exactly the round of the proof:
//   Sel(c) ~ Bern(eps/ell), Z_c ~ Bern(kappa - p*|P(c)|), blocked, killed, clean classes, trim.
// usage: stt_sim n ell w2 w4 eps gamma mode seed [every] [maxrounds]
//   w2 = d_2/ell, w4 = 3 d_4/ell^3 (initial weights), mode 0 = proof schedule cap*(1-eps/2),
//   mode 1 = adaptive cap (cap = current max weight).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
static uint64_t S;
static inline uint64_t rnd(void){ S^=S>>12; S^=S<<25; S^=S>>27; return S*2685821657736338717ULL; }
static inline double U(void){ return (rnd()>>11)*(1.0/9007199254740992.0); }
int main(int argc,char**argv){
  if(argc<9){fprintf(stderr,"args\n");return 1;}
  int n=atoi(argv[1]), ell0=atoi(argv[2]); double w2=atof(argv[3]), w4=atof(argv[4]);
  double eps=atof(argv[5]), gam=atof(argv[6]); int mode=atoi(argv[7]); int every=argc>9?atoi(argv[9]):5; int maxr=argc>10?atoi(argv[10]):2000; S=strtoull(argv[8],0,10)*0x9E3779B97F4A7C15ULL+1;
  int NC=n*ell0;
  long d2=(long)llround(w2*ell0), d4=(long)llround(w4*(double)ell0*ell0*ell0/3.0);
  long Q=(long)(NC/2)*d2+(long)(NC/4)*d4+8;
  int32_t (*mem)[4]=malloc(sizeof(int32_t[4])*Q); unsigned char *st=calloc(Q,1); // st: bit0 dead, bits 1..4 matched mask
  unsigned char *osz=malloc(Q);
  long *deg=calloc(NC+1,sizeof(long));
  { // regular degrees: d2 random perfect matchings, d4 random partitions into 4-sets; same-class collisions repaired by swaps
    int32_t *perm=malloc(sizeof(int32_t)*NC); for(int c=0;c<NC;c++)perm[c]=c; long q=0;
    for(long rep=0;rep<d2+d4;rep++){ int sz=rep<d2?2:4;
      for(int i=NC-1;i>0;i--){int j=rnd()%(i+1); int32_t t=perm[i];perm[i]=perm[j];perm[j]=t;}
      for(int pass=0;pass<50;pass++){ int bad=0; for(int g=0;g+sz<=NC;g+=sz){ for(int i=1;i<sz;i++)for(int j=0;j<i;j++) if(perm[g+i]/ell0==perm[g+j]/ell0){ int o=rnd()%NC; int32_t t=perm[g+i];perm[g+i]=perm[o];perm[o]=t; bad=1; } } if(!bad)break; }
      for(int g=0;g+sz<=NC;g+=sz){ osz[q]=sz; for(int i=0;i<4;i++)mem[q][i]=i<sz?perm[g+i]:-1; int ok=1; for(int i=1;i<sz;i++)for(int j=0;j<i;j++) if(perm[g+i]/ell0==perm[g+j]/ell0)ok=0; if(!ok)continue; for(int i=0;i<sz;i++)deg[mem[q][i]+1]++; q++; } }
    Q=q; free(perm); }
  for(int c=0;c<NC;c++)deg[c+1]+=deg[c];
  int32_t *adj=malloc(sizeof(int32_t)*deg[NC]); long *pos=malloc(sizeof(long)*NC); memcpy(pos,deg,sizeof(long)*NC);
  for(long q=0;q<Q;q++)for(int i=0;i<osz[q];i++)adj[pos[mem[q][i]]++]=(int32_t)q;
  unsigned char *listed=malloc(NC),*sel=malloc(NC),*zc=malloc(NC),*blk=malloc(NC),*matched=calloc(NC,1),*nl=malloc(NC);
  unsigned char *served=calloc(n,1);
  int *dd2=malloc(sizeof(int)*NC),*dd3=malloc(sizeof(int)*NC),*dd4=malloc(sizeof(int)*NC),*m2=malloc(sizeof(int)*NC),*stamp=malloc(sizeof(int)*NC);
  int *X2=malloc(sizeof(int)*NC),*X4=malloc(sizeof(int)*NC); int *cnt=malloc(sizeof(int)*n),*who=malloc(sizeof(int)*n),*buf=malloc(sizeof(int)*ell0);
  memset(listed,1,NC); for(int c=0;c<NC;c++)stamp[c]=-1;
  int ell=ell0; double cap=-1; int fails=0;
  printf("# n=%d ell=%d d2=%ld d4=%ld conflicts=%ld eps=%.3f gamma=%.3f mode=%d\n",n,ell0,d2,d4,Q,eps,gam,mode);
  printf("# rnd    ell    cap   maxw  meanw  predMean unsrv | l(1-kap) meanSurv minSurv gam_emp gam*sqrt(eps*l) | del2_emp X2/1stOrd model | del4_emp X4/1stOrd model\n");
  double w0act=0; int round=0;
  for(;;round++){
    memset(dd2,0,sizeof(int)*NC);memset(dd3,0,sizeof(int)*NC);memset(dd4,0,sizeof(int)*NC);memset(m2,0,sizeof(int)*NC);
    for(long q=0;q<Q;q++){ if(st[q]&1)continue; int r=0; for(int i=0;i<osz[q];i++) if(!(st[q]&(2<<i)))r++;
      for(int i=0;i<osz[q];i++) if(!(st[q]&(2<<i))){int c=mem[q][i]; if(r==2)dd2[c]++; else if(r==3)dd3[c]++; else if(r==4)dd4[c]++; else {printf("BUG residue %d\n",r);return 2;}} }
    for(int c=0;c<NC;c++){ if(!listed[c])continue; if(dd2[c]==0)continue;
      for(long a=deg[c];a<deg[c+1];a++){ long q=adj[a]; if(st[q]&1)continue; int r=0,o=-1; for(int i=0;i<osz[q];i++) if(!(st[q]&(2<<i))){r++; if(mem[q][i]!=c)o=mem[q][i];}
        if(r==2 && stamp[o]!=c){stamp[o]=c;m2[c]++;} }
      for(long a=deg[c];a<deg[c+1];a++){ long q=adj[a]; for(int i=0;i<osz[q];i++) if(mem[q][i]>=0 && stamp[mem[q][i]]==c) stamp[mem[q][i]]=-1; } }
    double maxw=0,sumw=0,maxfin=0; long nlist=0; int uns=0; for(int f=0;f<n;f++)uns+=!served[f];
    for(int c=0;c<NC;c++) if(listed[c]){ double L=ell; double w=dd2[c]/L+2.0*dd3[c]/(L*L)+3.0*dd4[c]/(L*L*L); if(w>maxw)maxw=w; sumw+=w; nlist++;
      double fn=2.0*dd2[c]/L+4.0*dd3[c]/(L*L)+8.0*dd4[c]/(L*L*L); if(fn>maxfin)maxfin=fn; }
    if(round==0){w0act=maxw; cap=maxw;}
    if(mode==1)cap=maxw;
    int stop = (mode==0)? (cap<=0.125) : (maxfin<=0.5);
    if(uns==0)stop=1;
    double kap=eps*cap, p=eps/ell;
    if(stop|| ell<4 || round>=maxr){ printf("%4d %5d %6.3f %6.3f %6.3f %6.3f   %6.3f   %6d   STOP (finish weight max=%.3f)\n",round,ell,cap,maxw,nlist?sumw/nlist:0,maxw/cap,w0act*pow(1-eps,round),uns,maxfin); break; }
    int rhoneg=0;
    for(int c=0;c<NC;c++){ sel[c]=0;zc[c]=0;blk[c]=0; if(!listed[c])continue; sel[c]=U()<p; double rho=kap-p*m2[c]; if(rho<-1e-12)rhoneg++; zc[c]=U()<rho; }
    for(long q=0;q<Q;q++){ if(st[q]&1)continue; int r=0,sc=0,un=-1; for(int i=0;i<osz[q];i++) if(!(st[q]&(2<<i))){r++; if(sel[mem[q][i]])sc++; else un=mem[q][i];}
      if(sc==r){ for(int i=0;i<osz[q];i++) if(!(st[q]&(2<<i))) blk[mem[q][i]]=1; } else if(sc==r-1) blk[un]=1; }
    memset(cnt,0,sizeof(int)*n);
    for(int c=0;c<NC;c++) if(listed[c]&&sel[c]){cnt[c/ell0]++;who[c/ell0]=c;}
    int newserved=0;
    for(int f=0;f<n;f++) if(!served[f]&&cnt[f]==1&&!blk[who[f]]){served[f]=1;matched[who[f]]=1;newserved++;}
    int ellp=(int)ceil(ell*(1-kap-gam*eps)); if(ellp<1)ellp=1;
    int minsurv=1<<30;
    for(int f=0;f<n;f++){ if(served[f])continue; int m=0; for(int c=f*ell0;c<(f+1)*ell0;c++) if(listed[c]&&!blk[c]&&!zc[c])buf[m++]=c; if(m<minsurv)minsurv=m; }
    int target=ellp; if(minsurv<ellp && minsurv< (1<<30)){fails++; target=minsurv;}
    memset(nl,0,NC);
    for(int f=0;f<n;f++){ if(served[f])continue; int m=0; for(int c=f*ell0;c<(f+1)*ell0;c++) if(listed[c]&&!blk[c]&&!zc[c])buf[m++]=c;
      for(int i=0;i<target;i++){int j=i+rnd()%(m-i); int t=buf[i];buf[i]=buf[j];buf[j]=t; nl[buf[i]]=1;} }
    // diagnostics (before trimming): X_r(c) = number of conflicts of residue size r through c with another member killed or in a clean class
    memset(X2,0,sizeof(int)*NC); memset(X4,0,sizeof(int)*NC);
    for(long q=0;q<Q;q++){ if(st[q]&1)continue; int r=0,nb=0,lastbad=-1; for(int i=0;i<osz[q];i++) if(!(st[q]&(2<<i))){r++; int c=mem[q][i]; if(blk[c]||zc[c]||served[c/ell0]){nb++;lastbad=c;}}
      if(r!=2&&r!=4)continue; if(nb==0)continue; int *X=r==2?X2:X4;
      for(int i=0;i<osz[q];i++) if(!(st[q]&(2<<i))){int c=mem[q][i]; if(nb>=2||c!=lastbad)X[c]++;} }
    double dl2=-1e9,dl4=-1e9,sx2=0,sd2=0,sx4=0,sd4=0; double L1=ell,L3=(double)ell*ell*ell;
    for(int c=0;c<NC;c++) if(listed[c]){ double a=((kap+eps)*dd2[c]-X2[c])/(eps*cap*L1); if(a>dl2)dl2=a; sx2+=X2[c]; sd2+=dd2[c];
      double b=(3*(kap+eps)*dd4[c]-X4[c])/(eps*cap*L3); if(b>dl4)dl4=b; sx4+=X4[c]; sd4+=dd4[c]; }
    double gemp=(ell*(1-kap)-minsurv)/(eps*ell);
    // exact one-member model (mean-field): u = P(member killed or its class clean)
    double md2=sd2/nlist, md4=sd4/nlist, mm2=0; { double t=0; for(int c=0;c<NC;c++) if(listed[c])t+=m2[c]; mm2=t/nlist; }
    double pib=1-exp(-p*md2-p*p*p*md4), rhob=kap-p*mm2; if(rhob<0)rhob=0; double pk=1-(1-pib)*(1-rhob);
    double pc=ell*p*pow(1-p,ell-1)*(1-pib); double u=pk+pc-pk*pc; double ex2=u/(kap+eps), ex4=(1-pow(1-u,3))/(3*(kap+eps));
    long nsurvtot=0,nuns=0; for(int f=0;f<n;f++){ if(served[f])continue; nuns++; for(int c=f*ell0;c<(f+1)*ell0;c++) if(listed[c]&&!blk[c]&&!zc[c])nsurvtot++; }
    double meansurv=nuns?(double)nsurvtot/nuns:0;
    for(long q=0;q<Q;q++){ if(st[q]&1)continue; for(int i=0;i<osz[q];i++) if(!(st[q]&(2<<i))){int c=mem[q][i]; if(matched[c]) st[q]|=(2<<i); else if(!nl[c]){st[q]|=1;break;}} }
    if(round<4 || round%every==0) printf("%4d %6d %6.3f %6.3f %6.3f  %6.3f  %5d | %7.1f %7.1f %7.1f %+6.3f %6.3f | %+6.3f %6.3f %6.3f | %+6.3f %6.3f %6.3f\n",round,ell,cap,maxw,sumw/nlist,w0act*pow(1-eps+gam*eps,round),uns,ell*(1-kap),meansurv,(double)minsurv,gemp,gemp*sqrt(eps*ell),dl2,sd2>0?sx2/sd2/(kap+eps):0,ex2,dl4,sd4>0?sx4/sd4/(3*(kap+eps)):0,ex4);
    memcpy(listed,nl,NC); ell=target;
    if(mode==0)cap*=(1-eps/2);
  }
  // finish greedily and verify
  int stuck=0; unsigned char *chosen=calloc(NC,1); for(int c=0;c<NC;c++)chosen[c]=matched[c];
  for(int f=0;f<n;f++){ if(served[f])continue; int m=0;
    for(int c=f*ell0;c<(f+1)*ell0;c++){ if(!listed[c])continue; int bad=0;
      for(long a=deg[c];a<deg[c+1]&&!bad;a++){ long q=adj[a]; if(st[q]&1)continue; int all=1; for(int i=0;i<osz[q];i++){int x=mem[q][i]; if(x!=c&&!chosen[x]){all=0;break;}} if(all)bad=1; }
      if(!bad)buf[m++]=c; }
    if(m==0){stuck++;continue;} chosen[buf[rnd()%m]]=1; }
  long viol=0; for(long q=0;q<Q;q++){int all=1; for(int i=0;i<osz[q];i++) if(!chosen[mem[q][i]]){all=0;break;} viol+=all;}
  int per=0; for(int f=0;f<n;f++){int m=0; for(int c=f*ell0;c<(f+1)*ell0;c++)m+=chosen[c]; per+=(m==1);}
  printf("# RESULT rounds=%d final_ell=%d listFailRounds=%d greedyStuck=%d classesWithOneChoice=%d/%d originalConflictsInside=%ld\n",round,ell,fails,stuck,per,n,viol);
  return 0;
}
