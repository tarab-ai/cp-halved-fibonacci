// AC + SAC with fact tracking; emits minimized certificate.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef long long ll;
int N,nD; ll D[64]; ll P,C; int nSL; ll SP[8],SC[8],SM[8]; int slpair=0;
ll *lo,*req; int *W; uint64_t *init;
ll cdiv(ll a,ll b){ return a>=0?(a+b-1)/b:-((-a)/b);} 
int inD(ll d){ int l=0,h=nD-1; while(l<=h){int m=(l+h)/2; if(D[m]==d) return 1; if(D[m]<d) l=m+1; else h=m-1;} return 0; }
int conflict(int a,ll va,int b,ll vb){ if(a>b){int t=a;a=b;b=t; ll s=va;va=vb;vb=s;} ll d=vb-va; if(d<=0) return 1; if(inD(d)) return 1; if(slpair && d<req[b-a]) return 1; return 0; }
// neighbors
int **nb; int *nnb, *cnb;
void addnb(int a,int b){ for(int i=0;i<nnb[a];i++) if(nb[a][i]==b) return; if(nnb[a]==cnb[a]){cnb[a]=cnb[a]*2+4; nb[a]=realloc(nb[a],sizeof(int)*cnb[a]);} nb[a][nnb[a]++]=b; }
ll hi0(int n){ return lo[n]+63-__builtin_clzll(init[n]); }
// facts
typedef struct { int a; int v; int b; int nh; int *h; int global; } Fact;
Fact *F; int nF=0, cF=0;
int newfact(int a,int v,int b,int nh,int *h){ if(nF==cF){cF=cF*2+1024;F=realloc(F,sizeof(Fact)*cF);} F[nF].a=a;F[nF].v=v;F[nF].b=b;F[nF].nh=nh;F[nF].h=nh?malloc(sizeof(int)*nh):0; if(nh) memcpy(F[nF].h,h,sizeof(int)*nh); F[nF].global=0; return nF++; }
uint64_t *dom; int *fid; // fid[n*64+i] fact id that removed value i of n (-1 if present / initial-absent = -2)
int *queue,*inq; int qh,qt; 
int revise(int a,int b){ // remove values of a unsupported by dom b; return -1 wipeout else changed flag
  int changed=0; int hb[64];
  for(int i=0;i<W[a];i++) if(dom[a]>>i&1){ ll va=lo[a]+i; int sup=0, nh=0;
     for(int j=0;j<W[b];j++){ if(!(init[b]>>j&1)) continue; ll vb=lo[b]+j; if(conflict(a,va,b,vb)) continue; if(dom[b]>>j&1){sup=1;break;} hb[nh++]=fid[b*64+j]; }
     if(!sup){ int f=newfact(a,i,b,nh,hb); dom[a]&=~(1ULL<<i); fid[a*64+i]=f; changed=1; } }
  if(!dom[a]) return -1; return changed; }
int wipe; 
int propagate(){ // returns 0 on wipeout (wipe=index)
  while(qh!=qt){ int a=queue[qh]; qh=(qh+1)%(N+2); inq[a]=0;
    for(int k=0;k<nnb[a];k++){ int b=nb[a][k]; int r=revise(b,a); if(r<0){ wipe=b; return 0;} if(r>0 && !inq[b]){ inq[b]=1; queue[qt]=b; qt=(qt+1)%(N+2);} } }
  return 1; }
void push(int a){ if(!inq[a]){inq[a]=1;queue[qt]=a;qt=(qt+1)%(N+2);} }
// cone marking
char *mark;
void markcone(int f){ // iterative
  if(f<0||mark[f]) return;
  int *st=malloc(sizeof(int)*(nF+1)); int sp=0; st[sp++]=f; mark[f]=1;
  while(sp){ int g=st[--sp]; for(int i=0;i<F[g].nh;i++){ int h=F[g].h[i]; if(h>=0 && !mark[h]){ mark[h]=1; st[sp++]=h; } } }
  free(st); }
FILE *out; long nsteps=0;
int main(int argc,char**argv){
  int ai=1; slpair=atoi(argv[ai++]); ll capT=atoll(argv[ai++]); P=atoll(argv[ai++]); C=atoll(argv[ai++]); N=atoi(argv[ai++]); nD=atoi(argv[ai++]); for(int i=0;i<nD;i++) D[i]=atoll(argv[ai++]);
  nSL=atoi(argv[ai++]); for(int s=0;s<nSL;s++){SP[s]=atoll(argv[ai++]);SC[s]=atoll(argv[ai++]);SM[s]=atoll(argv[ai++]);}
  out=fopen(argv[ai++],"w");
  lo=malloc(sizeof(ll)*(N+1)); req=malloc(sizeof(ll)*(N+1)); W=malloc(sizeof(int)*(N+1)); init=malloc(8*(N+1));
  for(int k=0;k<=N;k++){ ll r=k; for(int s=0;s<nSL;s++){ ll q=cdiv(SP[s]*k-SM[s],SC[s]); if(q>r) r=q;} req[k]=r; }
  for(int n=0;n<=N;n++){ ll l=n==0?0:req[n], h=n==0?0:(P*n-1)/C; if(capT>0 && n==N){ ll cc=P*n-capT; ll h2= cc<0? -1 : cc/C; if(h2<h) h=h2; } if(h<l){ if(n==N){ fprintf(out,"W %d\n",N); printf("INFEASIBLE: empty\n"); return 0;} printf("empty %d\n",n);return 0;} if(h-l+1>64){printf("wide\n");return 1;} lo[n]=l; W[n]=h-l+1; init[n]=(W[n]==64)?~0ULL:((1ULL<<W[n])-1); }
  nb=calloc(N+1,sizeof(int*)); nnb=calloc(N+1,sizeof(int)); cnb=calloc(N+1,sizeof(int));
  for(int n=0;n<N;n++){ addnb(n,n+1); addnb(n+1,n); }
  for(int a=0;a<=N;a++){ int b=a+1; for(int di=0;di<nD;di++){ ll d=D[di]; 
      for(int bb=a+1;bb<=N;bb++){ if(lo[bb]-hi0(a)>d) break; if(hi0(bb)-lo[a]>=d){ addnb(a,bb); addnb(bb,a);} } } }
  if(slpair) for(int a=0;a<=N;a++) for(int b=a+1;b<=N;b++) if(lo[b]-hi0(a)<req[b-a]){ addnb(a,b); addnb(b,a);} 
  long ne=0; for(int n=0;n<=N;n++) ne+=nnb[n]; fprintf(stderr,"edges %ld\n",ne/2);
  dom=malloc(8*(N+1)); memcpy(dom,init,8*(N+1)); fid=malloc(sizeof(int)*64*(N+1)); for(int i=0;i<64*(N+1);i++) fid[i]=-2;
  queue=malloc(sizeof(int)*(N+2)); inq=calloc(N+2,sizeof(int)); qh=qt=0; mark=0;
  // global AC
  for(int n=0;n<=N;n++) push(n);
  // record of global sequence: list of items: either fact id (global derivation) or probe record
  typedef struct { int kind; int f; int n,v; int first,last; int wipe; int wf[64]; } Item; // kind0: fact; kind1: probe (facts first..last local, then global fact f)
  Item *items=malloc(sizeof(Item)*400000); int nit=0;
  int startF=nF; int ok=propagate();
  for(int f=startF; f<nF; f++){ items[nit].kind=0; items[nit].f=f; nit++; F[f].global=1; }
  int finalwipe=-1;
  if(!ok){ finalwipe=wipe; }
  uint64_t *save=malloc(8*(N+1)); int *savefid=malloc(sizeof(int)*64*(N+1));
  long probes=0, kills=0;
  int changed=1;
  while(finalwipe<0 && changed){ changed=0;
    for(int n=1;n<=N && finalwipe<0;n++) for(int i=0;i<W[n] && finalwipe<0;i++) if(dom[n]>>i&1){ if(__builtin_popcountll(dom[n])==1) break;
      memcpy(save,dom,8*(N+1)); memcpy(savefid,fid,sizeof(int)*64*(N+1)); int f0=nF;
      // assumption: remove other values of n with fact id -3 (assumption)
      for(int j=0;j<W[n];j++) if(j!=i && (dom[n]>>j&1)){ dom[n]&=~(1ULL<<j); fid[n*64+j]=-3; }
      qh=qt=0; memset(inq,0,sizeof(int)*(N+2)); push(n); probes++;
      int r=propagate();
      if(!r){ for(int j=0;j<64;j++) items[nit].wf[j]= (j<W[wipe] && (init[wipe]>>j&1)) ? fid[wipe*64+j] : -1; }
      memcpy(dom,save,8*(N+1)); memcpy(fid,savefid,sizeof(int)*64*(N+1));
      if(!r){ // kill: record probe item
        kills++; changed=1; int f1=nF; 
        // wipe of index wipe: hints = fids of all init values of wipe at that time -> need the local fids; recompute: create pseudo fact
        items[nit].kind=1; items[nit].n=n; items[nit].v=i; items[nit].first=f0; items[nit].last=f1; items[nit].wipe=wipe; 
        int gf=newfact(n,i,-1,0,0); F[gf].global=1; items[nit].f=gf; nit++;
        dom[n]&=~(1ULL<<i); fid[n*64+i]=gf;
        qh=qt=0; memset(inq,0,sizeof(int)*(N+2)); push(n); int s0=nF; int ok2=propagate();
        for(int f=s0; f<nF; f++){ items[nit].kind=0; items[nit].f=f; nit++; F[f].global=1; }
        if(!ok2){ finalwipe=wipe; }
      } else { nF=f0; }
    }
  }
  fprintf(stderr,"probes %ld kills %ld facts %d final %d\n",probes,kills,nF,finalwipe);
  if(finalwipe<0){ printf("CONSISTENT\n"); return 0; }
  // Minimize: need cone from final wipeout. Final wipe index: all init values of finalwipe removed; their fids in current fid (after last propagate which wiped: fid holds them)
  mark=calloc(nF+1,1);
  for(int j=0;j<W[finalwipe];j++) if(init[finalwipe]>>j&1) markcone(fid[finalwipe*64+j]);
  // probes: if probe's global fact marked, mark its local cone. Local cone: wipe index's values' fids at the time... we didn't save; approximate: mark all local facts of the probe that are in cone of local facts that removed values of wipe index.
  // process items in reverse
  for(int t=nit-1;t>=0;t--) if(items[t].kind==1 && mark[items[t].f]){
      for(int j=0;j<64;j++) markcone(items[t].wf[j]);
  }
  // Note: cone of local wipe also references global facts (marked through markcone). Re-run reverse pass to catch probes marked later
  int again=1; while(again){ again=0; for(int t=nit-1;t>=0;t--) if(items[t].kind==1 && mark[items[t].f]){ for(int j=0;j<64;j++){ int f=items[t].wf[j]; if(f>=0 && !mark[f]){ markcone(f); again=1;} } } }
  long g=0,l=0,pr=0;
  for(int t=0;t<nit;t++){ if(items[t].kind==0){ if(mark[items[t].f]){ g++; fprintf(out,"R %d %d %d\n",F[items[t].f].a,F[items[t].f].v,F[items[t].f].b);} }
    else if(mark[items[t].f]){ pr++; fprintf(out,"P %d %d\n",items[t].n,items[t].v); for(int f=items[t].first; f<items[t].last; f++) if(mark[f]){ l++; fprintf(out,"R %d %d %d\n",F[f].a,F[f].v,F[f].b);} fprintf(out,"E %d\n",items[t].wipe);} }
  fprintf(out,"W %d\n",finalwipe);
  printf("INFEASIBLE: global steps %ld, probes %ld, local steps %ld\n",g,pr,l);
}
