/* simple.c + optional remainder bounds. flags bitmask:
   1 row lookahead (need <= rem*max of row r beyond j)
   2 row remainder: hp <= rem(rem-1), and (R)(hp+rem) >= rem^2 (Cauchy-Schwarz), rem=0 -> hp=0
   4 column remainder same bounds */
#include <stdio.h>
#include <stdlib.h>
static int N,K,H,L,F,VMAX;
static int M[20][20];
static long long ev[20]; static long long evals=0, passed=0, lvl[20];
static int remok(int rem,int hp,int R){ if(rem<0||hp<0) return 0; if(R==0) return rem==0&&hp==0;
  if(hp>rem*(rem-1)) return 0; if((long)R*(hp+rem)<(long)rem*rem) return 0; return 1;}
static int stepOK(int i,int j){
  int s=0,h=0; for(int c=0;c<=j;c++){s+=M[i][c];h+=M[i][c]*(M[i][c]-1);}
  if(s>K||h>H) return 0; if(j==N-1&&(s!=K||h!=H)) return 0;
  if((F&2)&&!remok(K-s,H-h,N-1-j)) return 0;
  int rem=K-s;
  s=0;h=0; for(int r=0;r<=i;r++){s+=M[r][j];h+=M[r][j]*(M[r][j]-1);}
  if(s>K||h>H) return 0; if(i==N-1&&(s!=K||h!=H)) return 0;
  if((F&4)&&!remok(K-s,H-h,N-1-i)) return 0;
  for(int r=0;r<i;r++){int p=0; for(int c=0;c<=j;c++) p+=M[i][c]*M[r][c]; if(p>L) return 0; if(j==N-1&&p!=L) return 0;
     if(F&1){int mx=0; for(int c=j+1;c<N;c++) if(M[r][c]>mx) mx=M[r][c]; if(L-p>rem*mx) return 0;}}
  for(int c=0;c<j;c++){int p=0; for(int r=0;r<=i;r++) p+=M[r][c]*M[r][j]; if(p>L) return 0; if(i==N-1&&p!=L) return 0;}
  if(i>0){int eq=1; for(int c=0;c<j;c++) if(M[i][c]!=M[i-1][c]) {eq=0;break;} if(eq&&M[i][j]>M[i-1][j]) return 0;}
  if(j>0){int eq=1; for(int r=0;r<i;r++) if(M[r][j]!=M[r][j-1]) {eq=0;break;} if(eq&&M[i][j]>M[i][j-1]) return 0;}
  return 1;
}
static void dfs(int t){
  if(t==N*N){printf("SOLUTION\n");return;}
  int i=t/N,j=t%N; if(j==0) lvl[i]++;
  for(int v=0;v<=VMAX;v++){M[i][j]=v; evals++; ev[i]++; if(stepOK(i,j)){passed++; dfs(t+1);} }
  M[i][j]=0;
}
int main(int c,char**v){N=atoi(v[1]);K=atoi(v[2]);H=atoi(v[3]);L=atoi(v[4]);F=atoi(v[5]);
 VMAX=0; while((VMAX+1)*VMAX<=H) VMAX++;
 dfs(0); for(int i=0;i<N;i++) if(lvl[i]) printf("row %d entered %lld evals %lld\n",i,lvl[i],ev[i]);
 printf("F %d evals %lld passed %lld\n",F,evals,passed); return 0;}
