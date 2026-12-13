/* Cell-by-cell DFS with only the simple necessary conditions used in the Lean checker.
   Counts step-check evaluations. Usage: simple N K H L [lookahead] */
#include <stdio.h>
#include <stdlib.h>
static int N,K,H,L,LA,VMAX;
static int M[20][20];
static long long evals=0, passed=0, lvl[20];
static int stepOK(int i,int j){
  int s=0,h=0; for(int c=0;c<=j;c++){s+=M[i][c];h+=M[i][c]*(M[i][c]-1);}
  if(s>K||h>H) return 0; if(j==N-1&&(s!=K||h!=H)) return 0;
  s=0;h=0; for(int r=0;r<=i;r++){s+=M[r][j];h+=M[r][j]*(M[r][j]-1);}
  if(s>K||h>H) return 0; if(i==N-1&&(s!=K||h!=H)) return 0;
  for(int r=0;r<i;r++){int p=0; for(int c=0;c<=j;c++) p+=M[i][c]*M[r][c]; if(p>L) return 0; if(j==N-1&&p!=L) return 0;
     if(LA){int rem=K; for(int c=0;c<=j;c++) rem-=M[i][c]; int mx=0; for(int c=j+1;c<N;c++) if(M[r][c]>mx) mx=M[r][c]; if(L-p>rem*mx) return 0;}}
  for(int c=0;c<j;c++){int p=0; for(int r=0;r<=i;r++) p+=M[r][c]*M[r][j]; if(p>L) return 0; if(i==N-1&&p!=L) return 0;}
  if(i>0){int eq=1; for(int c=0;c<j;c++) if(M[i][c]!=M[i-1][c]) {eq=0;break;} if(eq&&M[i][j]>M[i-1][j]) return 0;}
  if(j>0){int eq=1; for(int r=0;r<i;r++) if(M[r][j]!=M[r][j-1]) {eq=0;break;} if(eq&&M[i][j]>M[i][j-1]) return 0;}
  return 1;
}
static void dfs(int t){
  if(t==N*N){printf("SOLUTION\n");return;}
  int i=t/N,j=t%N; if(j==0) lvl[i]++;
  for(int v=0;v<=VMAX;v++){M[i][j]=v; evals++; if(stepOK(i,j)){passed++; dfs(t+1);} }
  M[i][j]=0;
}
int main(int c,char**v){N=atoi(v[1]);K=atoi(v[2]);H=atoi(v[3]);L=atoi(v[4]);LA=c>5?atoi(v[5]):0;
 VMAX=0; while((VMAX+1)*VMAX<=H) VMAX++;
 dfs(0); for(int i=0;i<N;i++) printf("row %d entered %lld\n",i,lvl[i]);
 printf("VMAX %d evals %lld passed %lld\n",VMAX,evals,passed); return 0;}
