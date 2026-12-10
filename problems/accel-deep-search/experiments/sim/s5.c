#include "common.h"
static stk L={0},R={0}; static u64 a,b,d,n;
static u64 bump1(){ if(R.n==0) return 0; return R.v[--R.n]+1; }
static u64 bump2(){ if(L.n==0) return 1; return L.v[--L.n]+2; }
static void stepZero(u64 bb,u64 dd){ u64 c=bump2();
  if(bb==0){ u64 r=bump1(); a=dd+1; b=c; d=r; }
  else if(bb==1){ a=0; b=c; d=dd+1; }
  else { a=bb-2; b=c; d=0; push(&R,dd); } }
static void stepOne(u64 bb){
  if(R.n==0){ a=0; b=bb+5; d=0; return; }
  u64 r0=R.v[--R.n];
  if(r0==0){ if(R.n==0){ a=0; b=bb+5; d=0; return; }
    u64 r2=R.v[--R.n]; u64 r=bump1(); a=r2+1; b=bb+5; d=r; }
  else { u64 r=bump1(); a=r0-1; b=bb+5; d=r; } }
int main(int argc,char**argv){
  u64 N=strtoull(argv[1],0,10), rep=strtoull(argv[2],0,10);
  a=0;b=0;d=0;
  for(n=0;n<N;n++){
    if(d==0){ u64 q=a/3, am=a%3; u64 b1=b+2*q; CHK(b1);
      if(q){ if(R.n==0) push(&R,q-1); else { R.v[R.n-1]+=q; CHK(R.v[R.n-1]); } }
      if(am==0) stepZero(b1,0);
      else if(am==1) stepOne(b1);
      else { u64 r=bump1(); a=0; b=b1+2; d=r+1; }
    } else {
      if(a==0) stepZero(b,d);
      else if(a==1){ printf("HALT at macro step %llu CR(1,%llu,|L|=%zu,%llu,|R|=%zu)\n",n,b,L.n,d,R.n); return 0; }
      else { u64 r=bump1(); push(&L,b); u64 na=d, nb=a-1; a=na; b=nb; d=r; }
    }
    CHK(a); CHK(b); CHK(d);
    if(L.n>maxL)maxL=L.n; if(R.n>maxR)maxR=R.n;
    if(rep && n%rep==0){ printf("%llu a=%llu b=%llu d=%llu |L|=%zu |R|=%zu maxL=%zu maxR=%zu maxv=%llu\n",n,a,b,d,L.n,R.n,maxL,maxR,maxv); fflush(stdout);} 
  }
  printf("no halt in %llu steps; maxL=%zu maxR=%zu maxv=%llu\n",N,maxL,maxR,maxv);
}
