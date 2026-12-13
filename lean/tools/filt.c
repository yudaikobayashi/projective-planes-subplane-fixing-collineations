/* Filtered candidate-list search (model for the Lean checker).
   row0 = nonincreasing vector of allowed type; list1 = all v (sum K, H, pairwise products <= L, ip(v,row0)=L, v <lex row0).
   node(k rows): list_k; child candidate c in list_k with c <lex row_{k-1}, column conditions; list_{k+1} = filter(list_k, ip(.,c)=L). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N 17
static int K=14,H=22,L=10;
typedef unsigned char row[N];
static row *pool; static long long npool=0, cap=0;
static int M[N][N];
static long long work=0, nodes[N+1], picks=0;
static row cur; static row r0;
static void push(row v){ if(npool==cap){cap=cap?cap*2:1<<20; pool=realloc(pool,cap*sizeof(row));} memcpy(pool[npool++],v,N);}
static int ip(const unsigned char*a,const unsigned char*b){int s=0;for(int c=0;c<N;c++)s+=a[c]*b[c];return s;}
static int lexlt(const unsigned char*a,const int*b){for(int c=0;c<N;c++){if(a[c]<b[c])return 1;if(a[c]>b[c])return 0;}return 0;}
static void gen(int j,int s,int h,int p){ /* generate list1 */
  if(j==N){ if(s==K&&h==H&&p==L){ push(cur);} return;}
  for(int v=0;v<=5;v++){ if(s+v>K||h+v*(v-1)>H||p+v*r0[j]>L) break;
    int ok=1; for(int c=0;c<j;c++) if(cur[c]*v>L) ok=0; if(!ok) continue;
    cur[j]=v; gen(j+1,s+v,h+v*(v-1),p+v*r0[j]); }
}
static void search(int k, long long lo, long long hi){ /* list_k = pool[lo..hi) */
  nodes[k]++;
  if(k==N){printf("SOLUTION\n");return;}
  for(long long q=lo;q<hi;q++){ const unsigned char*c=pool[q]; work++;
    if(!lexlt(c,M[k-1])) continue;
    int ok=1;
    for(int j=0;j<N&&ok;j++){int s=c[j],h=c[j]*(c[j]-1); for(int r=0;r<k;r++){s+=M[r][j];h+=M[r][j]*(M[r][j]-1);} if(s>K||h>H) ok=0;}
    for(int j=1;j<N&&ok;j++){int eq=1; for(int r=0;r<k;r++) if(M[r][j]!=M[r][j-1]){eq=0;break;} if(eq&&c[j]>c[j-1]) ok=0;}
    for(int a=0;a<N&&ok;a++) if(c[a]) for(int b=a+1;b<N&&ok;b++){int p=c[a]*c[b]; for(int r=0;r<k;r++) p+=M[r][a]*M[r][b]; if(p>L) ok=0;}
    if(!ok) continue;
    picks++;
    for(int j=0;j<N;j++) M[k][j]=c[j];
    long long nlo=npool;
    for(long long t=lo;t<hi;t++){ work++; if(ip(pool[t],c)==L) push(pool[t]); }
    search(k+1,nlo,npool);
    npool=nlo;
  }
}
int main(){
  int types[3][N]={{5,2,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0},{4,2,2,2,2,2,0},{3,3,3,2,2,1,0}};
  for(int t=0;t<3;t++){ for(int j=0;j<N;j++){r0[j]=types[t][j];M[0][j]=types[t][j];}
    npool=0; gen(0,0,0,0); long long n1=npool; nodes[0]++;
    printf("row0 type %d list1 %lld\n",t,n1);
    search(1,0,n1);}
  for(int k=0;k<=N;k++) printf("level %d nodes %lld\n",k,nodes[k]);
  printf("work %lld picks %lld\n",work,picks);
}
