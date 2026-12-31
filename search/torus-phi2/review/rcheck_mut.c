/* Independent referee checker for Q4 (written from the report's rule table only).
   Usage: rcheck C R hidemode startvariant
   hidemode 0: straight distance-2 node hidden iff the neighbour between is occupied; diagonals never hidden.
   hidemode 1: additionally a diagonal (dx,dy) is hidden iff BOTH (dx,0) and (0,dy) are occupied.
   hidemode 2: additionally a diagonal is hidden iff EITHER (dx,0) or (0,dy) is occupied.
   Hidden nodes read as empty (the robot knows they are hidden since it sees the blocker).
   Every robot independently may take any of the 8 D4 frames each round. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static int C,R,HM;
static const int OFF[12][2]={{1,0},{-1,0},{0,1},{0,-1},{2,0},{-2,0},{0,2},{0,-2},{1,1},{1,-1},{-1,1},{-1,-1}};
static int offidx(int x,int y){for(int i=0;i<12;i++)if(OFF[i][0]==x&&OFF[i][1]==y)return i;return -1;}
/* D4: g(x,y) = (a x + b y, c x + d y) */
static const int G[8][4]={{1,0,0,1},{0,-1,1,0},{-1,0,0,-1},{0,1,-1,0},{-1,0,0,1},{1,0,0,-1},{0,1,1,0},{0,-1,-1,0}};
/* moves: 0 idle,1 E(+x),2 W,3 N(+y),4 S */
static const int MV[5][2]={{0,0},{1,0},{-1,0},{0,1},{0,-1}};
static int mvidx(int x,int y){for(int i=0;i<5;i++)if(MV[i][0]==x&&MV[i][1]==y)return i;return -1;}
static unsigned char table[4096]; static unsigned char defined[4096];
static int addrule(int n,const int (*v)[2],int m){
  for(int g=0;g<8;g++){int mask=0;for(int k=0;k<n;k++){int x=G[g][0]*v[k][0]+G[g][1]*v[k][1],y=G[g][2]*v[k][0]+G[g][3]*v[k][1];mask|=1<<offidx(x,y);}
    int mx=G[g][0]*MV[m][0]+G[g][1]*MV[m][1],my=G[g][2]*MV[m][0]+G[g][3]*MV[m][1];
    table[mask]|=1<<mvidx(mx,my);defined[mask]=1;}
  return 0;}
static void rules(void){
  int r0[1][2]={{0,0}}; (void)r0;
  addrule(0,NULL,0);
  {int v[][2]={{1,0}};addrule(1,v,2);}
  {int v[][2]={{2,0}};addrule(1,v,1);}
  {int v[][2]={{1,1}};addrule(1,v,0);}
  {int v[][2]={{1,1},{-1,1}};addrule(2,v,4);}
  {int v[][2]={{1,1},{-1,1},{-1,-1}};addrule(3,v,0);}
  {int v[][2]={{1,0},{1,1}};addrule(2,v,0);}
  {int v[][2]={{-1,0},{0,-1},{1,1}};addrule(3,v,MUTM);}
  {int v[][2]={{2,0},{1,1}};addrule(2,v,3);}
  {int v[][2]={{0,-1},{2,0},{1,1}};addrule(3,v,1);}
  {int v[][2]={{2,0},{0,2},{1,1}};addrule(3,v,0);}
  {int v[][2]={{2,0},{-2,0},{1,1}};addrule(3,v,0);}
}
#define N 4
static int md(int a,int m){a%=m;return a<0?a+m:a;}
static int nid(int x,int y){return md(x,C)+C*md(y,R);}
typedef uint64_t key;
static key enc(int *p){int q[N];memcpy(q,p,sizeof q);for(int i=1;i<N;i++){int t=q[i],j=i;while(j>0&&q[j-1]>t){q[j]=q[j-1];j--;}q[j]=t;}
  key k=0;for(int i=0;i<N;i++)k=k*65536+q[i];return k;}
static void dec(key k,int*p){for(int i=N-1;i>=0;i--){p[i]=k%65536;k/=65536;}}
/* hash */
static key *hk; static int *hv; static size_t HS;
static key *st; static int ns,cap;
static int *eu,*ev; static size_t ne,ecap;
static int lookup(key k,int ins){size_t h=(k*0x9E3779B97F4A7C15ULL)>>20; h%=HS; while(hv[h]>=0){if(hk[h]==k)return hv[h];h=(h+1)%HS;}
  if(!ins)return -1; if(ns==cap){cap*=2;st=realloc(st,cap*sizeof(key));} hk[h]=k;hv[h]=ns;st[ns]=k;return ns++;}
static int occ[400*400];
int main(int argc,char**argv){
  C=atoi(argv[1]);R=atoi(argv[2]);HM=atoi(argv[3]);int sv=argc>4?atoi(argv[4]):0;
  rules();
  HS=1<<22;hk=malloc(HS*sizeof(key));hv=malloc(HS*sizeof(int));memset(hv,-1,HS*sizeof(int));
  cap=1024;st=malloc(cap*sizeof(key));ecap=1<<20;eu=malloc(ecap*sizeof(int));ev=malloc(ecap*sizeof(int));
  int p0[N];
  if(sv==0){p0[0]=nid(0,0);p0[1]=nid(0,2);p0[2]=nid(1,1);p0[3]=nid(-4,2);}
  else if(sv==1){p0[0]=nid(0,0);p0[1]=nid(0,2);p0[2]=nid(1,1);p0[3]=nid(-4,4);}
  else if(sv==2){p0[0]=nid(0,0);p0[1]=nid(0,2);p0[2]=nid(1,1);p0[3]=nid(-4,0);}
  else {p0[0]=nid(0,0);p0[1]=nid(0,2);p0[2]=nid(1,1);p0[3]=nid(-4,-2);}
  lookup(enc(p0),1);
  long fails=0;
  for(int s=0;s<ns;s++){int p[N];dec(st[s],p);
    memset(occ,0,sizeof(int)*C*R);for(int i=0;i<N;i++)occ[p[i]]=1;
    int ms[N];
    for(int i=0;i<N;i++){int x=p[i]%C,y=p[i]/C;int o[12];for(int k=0;k<12;k++)o[k]=occ[nid(x+OFF[k][0],y+OFF[k][1])];
      int mask=0;for(int k=0;k<12;k++){int vis=o[k];int dx=OFF[k][0],dy=OFF[k][1];
        if(abs(dx)==2||abs(dy)==2){if(o[offidx(dx/2,dy/2)])vis=0;}
        else if(dx&&dy){int a=o[offidx(dx,0)],b=o[offidx(0,dy)];if(HM==1&&a&&b)vis=0;if(HM==2&&(a||b))vis=0;}
        if(vis)mask|=1<<k;}
      if(!defined[mask]){printf("UNDEFINED view mask %d at state %d robot %d\n",mask,s,i);return 2;}
      ms[i]=table[mask];}
    int ch[N];
    for(int c=0;c<625;c++){int cc=c,ok=1;for(int i=0;i<N;i++){ch[i]=cc%5;cc/=5;if(!(ms[i]>>ch[i]&1))ok=0;}
      if(!ok)continue; if(c>=625)break;
      int q[N];for(int i=0;i<N;i++)q[i]=nid(p[i]%C+MV[ch[i]][0],p[i]/C+MV[ch[i]][1]);
      for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){if(q[i]==q[j]){printf("COLLISION from state %d\n",s);return 3;}
        if(q[i]==p[j]&&q[j]==p[i]&&p[i]!=p[j]&&ch[i]){printf("SWAP from state %d\n",s);return 3;}}
      int t=lookup(enc(q),1);
      if(ne==ecap){ecap*=2;eu=realloc(eu,ecap*sizeof(int));ev=realloc(ev,ecap*sizeof(int));}
      eu[ne]=s;ev[ne]=t;ne++;}
  }
  /* PTE: for every node v, the subgraph of configs not occupying v must be acyclic */
  int *indeg=malloc(ns*sizeof(int)),*qu=malloc(ns*sizeof(int)),*has=malloc(ns*sizeof(int));
  int *off=calloc(ns+1,sizeof(int)),*adj=malloc(ne*sizeof(int));
  for(size_t e=0;e<ne;e++)off[eu[e]+1]++; for(int i=0;i<ns;i++)off[i+1]+=off[i];
  {int *pos=malloc(ns*sizeof(int));memcpy(pos,off,ns*sizeof(int));for(size_t e=0;e<ne;e++)adj[pos[eu[e]]++]=ev[e];free(pos);}
  int bad=0;
  for(int v=0;v<C*R;v++){
    for(int s=0;s<ns;s++){int p[N];dec(st[s],p);has[s]=0;for(int i=0;i<N;i++)if(p[i]==v)has[s]=1;indeg[s]=0;}
    int cnt=0;for(int s=0;s<ns;s++)if(!has[s]){cnt++;for(int e=off[s];e<off[s+1];e++)if(!has[adj[e]])indeg[adj[e]]++;}
    int h=0,tl=0;for(int s=0;s<ns;s++)if(!has[s]&&indeg[s]==0)qu[tl++]=s;
    while(h<tl){int s=qu[h++];for(int e=off[s];e<off[s+1];e++){int t=adj[e];if(!has[t]&&--indeg[t]==0)qu[tl++]=t;}}
    if(tl!=cnt){bad++;if(bad<=3)printf("PTE FAIL: node (%d,%d) avoided by a reachable cycle\n",v%C,v/C);}
  }
  printf("C=%d R=%d hm=%d start=%d states=%d edges=%zu %s\n",C,R,HM,sv,ns,ne,bad?"FAIL":"OK");
  return bad?1:0;}
