/* Model of the Lean checker: candidate lists filtered by monotone conditions at creation.
   flags: 1 = pair-product (column Gram) condition in filter. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N 17
static int GF; static int K=14,H=22,L=10,F;
typedef unsigned char row[N];
static row *pool; static long long npool=0, cap=0;
static int M[N][N], cs[N], ch[N], G[N][N];
static long long work=0, nodes[N+1], gennodes=0;
static row cur; static row r0;
static void push(const unsigned char* v){ if(npool==cap){cap=cap?cap*2:1<<20; pool=realloc(pool,cap*sizeof(row));} memcpy(pool[npool++],v,N);}
static int ip(const unsigned char*a,const unsigned char*b){int s=0;for(int c=0;c<N;c++)s+=a[c]*b[c];return s;}
static int lexlt(const unsigned char*a,const unsigned char*b){for(int c=0;c<N;c++){if(a[c]<b[c])return 1;if(a[c]>b[c])return 0;}return 0;}
static int feas(const unsigned char*d){ for(int j=0;j<N;j++){ if(cs[j]+d[j]>K||ch[j]+d[j]*(d[j]-1)>H) return 0;}
  if(F&1) for(int a=0;a<N;a++) if(d[a]) for(int b=a+1;b<N;b++) if(G[a][b]+d[a]*d[b]>L) return 0; return 1;}
static void gen(int j,int s,int h,int p){ gennodes++;
  if(j==N){ if(s==K&&h==H&&p==L&&lexlt(cur,r0)&&feas(cur)) push(cur); return;}
  for(int v=0;v<=5;v++){ if(s+v>K||h+v*(v-1)>H||p+v*r0[j]>L) break;
    int rem=K-s-v, hp=H-h-v*(v-1), need=L-p-v*r0[j], mx=0; for(int c=j+1;c<N;c++) if(r0[c]>mx) mx=r0[c];
    if((GF&1)&&hp>rem*(rem-1)) continue; if((GF&2)&&need>rem*mx) continue; if((GF&4)&&(N-1-j)*(hp+rem)<rem*rem) continue;
    cur[j]=v; gen(j+1,s+v,h+v*(v-1),p+v*r0[j]); }
}
static void addrow(int k,const unsigned char*c,int sg){ for(int j=0;j<N;j++){ if(sg>0) M[k][j]=c[j]; cs[j]+=sg*c[j]; ch[j]+=sg*c[j]*(c[j]-1);}
  for(int a=0;a<N;a++) for(int b=0;b<N;b++) G[a][b]+=sg*c[a]*c[b]; }
static void search(int k, long long lo, long long hi){
  nodes[k]++;
  if(k==N){printf("SOLUTION\n");return;}
  for(long long q=lo;q<hi;q++){ unsigned char c[N]; memcpy(c,pool[q],N);
    int ok=1;
    for(int j=1;j<N&&ok;j++){int eq=1; for(int r=0;r<k;r++) if(M[r][j]!=M[r][j-1]){eq=0;break;} if(eq&&c[j]>c[j-1]) ok=0;}
    if(!ok) continue;
    addrow(k,c,1);
    long long nlo=npool;
    for(long long t=lo;t<hi;t++){ work++; if(ip(pool[t],c)==L && lexlt(pool[t],c) && feas(pool[t])) push(pool[t]); }
    search(k+1,nlo,npool);
    npool=nlo; addrow(k,c,-1);
  }
}
int main(int argc,char**argv){ F=atoi(argv[1]); GF=atoi(argv[2]); int only=argc>3;
  int types[3][N]={{5,2,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0},{4,2,2,2,2,2,0},{3,3,3,2,2,1,0}};
  for(int t=0;t<3;t++){ for(int j=0;j<N;j++){r0[j]=types[t][j];} addrow(0,r0,1);
    npool=0; nodes[0]++; gen(0,0,0,0); long long n1=npool;
    printf("row0 type %d list1 %lld\n",t,n1);
    if(!only) search(1,0,n1); addrow(0,r0,-1);}
  for(int k=0;k<=N;k++) if(nodes[k]) printf("level %d nodes %lld\n",k,nodes[k]);
  printf("work %lld gennodes %lld\n",work,gennodes);
}
