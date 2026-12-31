/* Lazy rule-table search with conflict-directed backjumping.
   Fixed rules: a base table (e.g. CAT3).  Every other view is free; the first time a correct
   robot meets a free view in the exhaustive crash check, the search branches over its action
   (no-op first).  Oracle: exhaustive check (ring6 semantics) for every n in a list, F crashes.
   usage: search BASE.rules F "START" n1,n2,... [maxsteps] [fixed_noop_file]
   Output: a rule table extending BASE that passes the oracle, or UNSAT (relative to the base). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXK 8
#define MAXL 2048
#define W (MAXL/64)
static int K, n, F;
/* ---- views ---- */
static int mscode(const int*v){return v[0]*64+v[1]*8+v[2];}
typedef struct { uint32_t key; int nc, mv, level, used; } TE;   /* mv: 0, -1 toward A, +1 toward B */
#define TS (1<<16)
static TE tab[TS];
static TE* tfind(uint32_t key,int create){
  uint32_t h=(key*2654435761u)>>16;
  for(uint32_t i=h&(TS-1);;i=(i+1)&(TS-1)){
    if(!tab[i].used){ if(!create) return NULL; tab[i].used=1; tab[i].key=key; tab[i].level=-1; return &tab[i]; }
    if(tab[i].key==key) return &tab[i];
  }
}
/* level -1 = undecided; 0 = fixed; >0 decision level */
static uint32_t mkkey(int X,const int*own,const int*a,const int*b){
  return ((uint32_t)X<<27)|((uint32_t)mscode(own)<<18)|((uint32_t)mscode(a)<<9)|(uint32_t)mscode(b);
}
static void decode(uint32_t k,int*X,int*own,int*a,int*b){
  *X=k>>27; int o=(k>>18)&511,A=(k>>9)&511,B=k&511;
  own[0]=o/64;own[1]=o/8%8;own[2]=o%8; a[0]=A/64;a[1]=A/8%8;a[2]=A%8; b[0]=B/64;b[1]=B/8%8;b[2]=B%8;
}
/* compute view of robot i: canonical key, and direction of side A (-1 left, +1 right); sym flag */
static uint32_t viewof(const int*pos,const int*col,int i,int*dA,int*sym){
  int own[3]={0,0,0},l[3]={0,0,0},r[3]={0,0,0}; int p=pos[i];
  for(int j=0;j<K;j++){
    if(pos[j]==p&&j!=i) own[col[j]]++;
    if(pos[j]==(p+n-1)%n) l[col[j]]++;
    if(pos[j]==(p+1)%n) r[col[j]]++;
  }
  int cl=mscode(l), cr=mscode(r);
  *sym=(cl==cr);
  if(cl<=cr){ *dA=-1; return mkkey(col[i],own,l,r); }
  *dA=+1; return mkkey(col[i],own,r,l);
}
static void ms(const char*s,int*v){v[0]=v[1]=v[2]=0; if(strcmp(s,"-")) for(;*s;s++) v[*s-'0']++;}
static int PREF=0;
static void loadbase(const char*fn){
  FILE*f=fopen(fn,"r"); if(!f){perror(fn);exit(1);} char line[512];
  while(fgets(line,sizeof line,f)){
    if(line[0]=='#'||line[0]=='\n') continue;
    char L[16],X[16],S[16],R[16]; int nc,mv;
    if(sscanf(line,"%15s %15s %15s %15s %d %d",L,X,S,R,&nc,&mv)!=6) continue;
    int l[3],s[3],r[3]; ms(L,l); ms(S,s); ms(R,r); int x=atoi(X);
    int cl=mscode(l),cr=mscode(r); uint32_t key; int m=mv;
    if(cl<=cr) key=mkkey(x,s,l,r); else { key=mkkey(x,s,r,l); m=-mv; }
    if(cl==cr && mv!=0){ fprintf(stderr,"symmetric moving base rule\n"); exit(1); }
    TE*e=tfind(key,1);
    if(PREF){ e->nc=nc; e->mv=m; e->level=-2; continue; }
    if(e->level==0 && (e->nc!=nc||e->mv!=m)){ fprintf(stderr,"base conflict: %s",line); exit(1); }
    e->nc=nc; e->mv=m; e->level=0;
  }
  fclose(f);
}
/* ---- checker ---- */
typedef struct { uint64_t a,b; int32_t st; } Ent;
static Ent*H; static uint64_t HM; static long used_slots;
static Ent* look(uint64_t a,uint64_t b){
  uint64_t h=(a*0x9E3779B97F4A7C15ULL)^(b*0xC2B2AE3D27D4EB4FULL); h^=h>>29;
  for(uint64_t i=h&HM;;i=(i+1)&HM){
    if(H[i].st==0){H[i].a=a;H[i].b=b;return &H[i];}
    if(H[i].a==a&&H[i].b==b) return &H[i];
  }
}
typedef struct { int s,len; } Arc;
static int inarc(Arc v,int p){return ((p-v.s+n)%n)<v.len;}
static Arc extend(Arc v,int p){ if(v.len>=n||inarc(v,p)) return v;
  if(p==(v.s+n-1)%n){v.s=p;v.len++;return v;} if(p==(v.s+v.len)%n){v.len++;return v;}
  fprintf(stderr,"noncontig\n"); exit(2); }
static void enc(const int*pos,const int*col,int alive,int bud,Arc v,uint64_t*a,uint64_t*b){
  uint64_t x=0; for(int i=0;i<K;i++) x=x*256+pos[i];
  uint64_t y=0; for(int i=0;i<K;i++) y=y*4+col[i];
  int arc=v.len>=n?0xFFFF:v.s*256+v.len; *a=x; *b=((y*256+alive)*4+bud)*65536+arc; }
#define MAXD 4000
static int SP[MAXD][MAXK], SC[MAXD][MAXK], SA[MAXD]; static int depth;
static uint32_t undecided_key; static uint64_t conflict[W];
static void addconf(const int*pos,const int*col,int al){
  for(int i=0;i<K;i++) if(al>>i&1){ int dA,sym; uint32_t k=viewof(pos,col,i,&dA,&sym); TE*e=tfind(k,0);
    if(e&&e->level>0) conflict[e->level/64]|=1ULL<<(e->level%64); }
}
static void setfail(const int*pos,const int*col,int al){
  memset(conflict,0,sizeof conflict);
  for(int t=0;t<depth&&t<MAXD;t++) addconf(SP[t],SC[t],SA[t]);
  addconf(pos,col,al);
}
static long nst;
/* return 0 ok, 1 fail, 2 undecided */
static int dfs(const int*pos,const int*col,int alive,int bud,Arc vis){
  uint64_t ka,kb; enc(pos,col,alive,bud,vis,&ka,&kb);
  Ent*e=look(ka,kb);
  if(e->st==2) return 0;
  if(e->st==1){ setfail(pos,col,alive); return 1; }
  if(++used_slots>(long)(HM*0.7)){fprintf(stderr,"hash full\n");exit(3);}
  nst++;
  int nopt[MAXK],NC[MAXK][2],DP[MAXK][2]; int enabled=0;
  for(int i=0;i<K;i++){
    nopt[i]=0; if(!(alive>>i&1)) continue;
    int dA,sym; uint32_t k=viewof(pos,col,i,&dA,&sym); TE*t=tfind(k,0);
    if(!t||t->level<0){ undecided_key=k; return 2; }
    if(t->nc==col[i]&&t->mv==0) continue;
    if(t->mv==0){ nopt[i]=1; NC[i][0]=t->nc; DP[i][0]=0; }
    else if(sym){ nopt[i]=2; NC[i][0]=NC[i][1]=t->nc; DP[i][0]=-1; DP[i][1]=1; }
    else { nopt[i]=1; NC[i][0]=t->nc; DP[i][0]=-t->mv*dA; }
    enabled++;
  }
  if(!enabled){
    if(vis.len<n){ setfail(pos,col,alive); return 1; }
    e->st=2; return 0;
  }
  e->st=1;
  if(depth>=MAXD){fprintf(stderr,"depth\n");exit(4);}
  memcpy(SP[depth],pos,sizeof(int)*K); memcpy(SC[depth],col,sizeof(int)*K); SA[depth]=alive; depth++;
  int nch[MAXK]; for(int i=0;i<K;i++){
    if(!(alive>>i&1)) nch[i]=1; else if(nopt[i]==0) nch[i]=bud>0?2:1; else nch[i]=nopt[i]+(bud>0?2:0); }
  int ch[MAXK]={0};
  for(;;){
    int usedc=0,np[MAXK],nc[MAXK],nal=alive;
    for(int i=0;i<K;i++){ np[i]=pos[i]; nc[i]=col[i]; if(!(alive>>i&1)) continue;
      if(nopt[i]==0){ if(ch[i]==1){usedc++;nal&=~(1<<i);} continue; }
      if(ch[i]<nopt[i]){ nc[i]=NC[i][ch[i]]; np[i]=(pos[i]+DP[i][ch[i]]+n)%n; }
      else if(ch[i]==nopt[i]){ usedc++; nal&=~(1<<i); }
      else { usedc++; nal&=~(1<<i); nc[i]=NC[i][0]; } }
    if(usedc<=bud){ Arc nv=vis; for(int i=0;i<K;i++) nv=extend(nv,np[i]);
      int r=dfs(np,nc,nal,bud-usedc,nv); if(r) return r; }
    int i=0; while(i<K){ ch[i]++; if(ch[i]<nch[i]) break; ch[i]=0; i++; } if(i==K) break;
  }
  depth--; e=look(ka,kb); e->st=2; return 0;
}
static int sp0[MAXK], sc0[MAXK];
static int ns[64], nns;
static int check_all(void){
  for(int j=0;j<nns;j++){
    n=ns[j]; memset(H,0,(HM+1)*sizeof(Ent)); used_slots=0; depth=0;
    int pos[MAXK],col[MAXK]; int lo=sp0[0],hi=sp0[0];
    for(int i=0;i<K;i++){pos[i]=((sp0[i]%n)+n)%n; col[i]=sc0[i]; if(sp0[i]<lo)lo=sp0[i]; if(sp0[i]>hi)hi=sp0[i];}
    Arc v={((lo%n)+n)%n, hi-lo+1};
    int r=dfs(pos,col,(1<<K)-1,F,v);
    if(r) return r;
  }
  return 0;
}
/* ---- search ---- */
typedef struct { uint32_t key; int prefd, nopt, cur; int onc[9], omv[9]; uint64_t acc[W]; } Dec;
static Dec dec[MAXL]; static int nd=0;
static void assign(int L){ TE*e=tfind(dec[L].key,1); e->nc=dec[L].onc[dec[L].cur]; e->mv=dec[L].omv[dec[L].cur]; e->level=L; }
static void unassign(int L){ TE*e=tfind(dec[L].key,0); e->level=dec[L].prefd?-2:-1; e->nc=dec[L].onc[0]; e->mv=dec[L].omv[0]; }
static void pview(uint32_t k,FILE*o){ int X,own[3],a[3],b[3]; decode(k,&X,own,a,b);
  char s[3][16]; int*v[3]={a,own,b};
  for(int q=0;q<3;q++){ int z=0; for(int c=0;c<3;c++) for(int m=0;m<v[q][c];m++) s[q][z++]='0'+c; if(!z) s[q][z++]='-'; s[q][z]=0; }
  fprintf(o,"%s %d %s %s",s[0],X,s[1],s[2]); }
static void dump(FILE*o){
  for(int L=1;L<nd;L++){ TE*e=tfind(dec[L].key,0); if(e->nc==(int)(dec[L].key>>27)&&e->mv==0) continue;
    pview(dec[L].key,o); fprintf(o,"   %d %+d\n",e->nc,e->mv); }
}
static void dumpnoop(FILE*o){
  for(int L=1;L<nd;L++){ TE*e=tfind(dec[L].key,0); if(!(e->nc==(int)(dec[L].key>>27)&&e->mv==0)) continue;
    fprintf(o,"# noop "); pview(dec[L].key,o); fprintf(o,"\n"); }
}
int main(int argc,char**argv){
  if(argc<5){fprintf(stderr,"usage\n");return 1;}
  loadbase(argv[1]); F=atoi(argv[2]);
  if(getenv("PREFS")){ PREF=1; loadbase(getenv("PREFS")); PREF=0; }
  K=0; { char*s=strdup(argv[3]); for(char*t=strtok(s," ");t;t=strtok(NULL," ")){ sscanf(t,"%d:%d",&sp0[K],&sc0[K]); K++; } }
  nns=0; { char*s=strdup(argv[4]); for(char*t=strtok(s,",");t;t=strtok(NULL,",")) ns[nns++]=atoi(t); }
  long maxsteps=argc>5?atol(argv[5]):100000;
  int symmove = getenv("SYMMOVE")!=NULL;
  HM=(1ULL<<22)-1; H=calloc(HM+1,sizeof(Ent));
  nd=1; long steps=0; int maxnd=0;
  for(;;){
    if(++steps>maxsteps){ printf("GAVE UP after %ld steps, depth %d (max %d)\n",steps,nd-1,maxnd); return 0; }
    int r=check_all();
    if(r==0){ printf("FOUND after %ld steps, %d decisions\n",steps,nd-1); dump(stdout); dumpnoop(stdout); return 0; }
    if(r==2){
      if(nd>=MAXL){fprintf(stderr,"too many levels\n");return 1;}
      Dec*d=&dec[nd]; d->key=undecided_key; d->cur=0; memset(d->acc,0,sizeof d->acc);
      int X=undecided_key>>27; int own[3],a[3],b[3]; decode(undecided_key,&X,own,a,b);
      int sym=(mscode(a)==mscode(b)); d->nopt=0;
      TE*pe=tfind(undecided_key,0); d->prefd=(pe&&pe->level==-2);
      if(d->prefd){ d->onc[d->nopt]=pe->nc; d->omv[d->nopt++]=pe->mv; }
      if(!(d->prefd&&pe->nc==X&&pe->mv==0)){ d->onc[d->nopt]=X; d->omv[d->nopt++]=0; }
      for(int c=0;c<3;c++) if(c!=X && !(d->prefd&&pe->nc==c&&pe->mv==0)){ d->onc[d->nopt]=c; d->omv[d->nopt++]=0; }
      if(!sym||symmove) for(int c=0;c<3;c++) for(int m=-1;m<=1;m+=2){ if(sym&&m==1) continue; if(d->prefd&&pe->nc==(c+X)%3&&pe->mv==m) continue; d->onc[d->nopt]=(c+X)%3; d->omv[d->nopt++]=m; }
      assign(nd); nd++; if(nd>maxnd) maxnd=nd;
      continue;
    }
    /* failure: backjump */
    uint64_t C[W]; memcpy(C,conflict,sizeof C);
    for(;;){
      int L=-1; for(int w=W-1;w>=0&&L<0;w--) if(C[w]) L=w*64+63-__builtin_clzll(C[w]);
      if(L<=0){ printf("UNSAT relative to the base (steps %ld)\n",steps); return 0; }
      while(nd-1>L){ unassign(nd-1); nd--; }
      C[L/64]&=~(1ULL<<(L%64));
      for(int w=0;w<W;w++) dec[L].acc[w]|=C[w];
      dec[L].cur++;
      if(dec[L].cur<dec[L].nopt){ assign(L); break; }
      memcpy(C,dec[L].acc,sizeof C); unassign(L); nd--;
    }
    if(steps%2000==0){ fprintf(stderr,"steps %ld depth %d\n",steps,nd-1); }
  }
}
