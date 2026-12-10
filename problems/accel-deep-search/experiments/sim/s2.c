#include "common.h"
int main(int argc,char**argv){
  u64 N=strtoull(argv[1],0,10), rep=strtoull(argv[2],0,10);
  stk L={0},R={0}; int t=0; u64 a=1,b=0,n; u64 halts=0;
  for(n=0;n<N;n++){
    if(t==0){
      u64 k=a/2;
      if(a%2==0){ u64 na=b+k; CHK(na);
        if(R.n==0) push(&R,k); else { R.v[R.n-1]+=k+1; CHK(R.v[R.n-1]); }
        t=1; a=na;
      } else {
        u64 nb=b+k+2; CHK(nb);
        if(L.n==0) push(&L,0); else L.v[L.n-1]++;
        if(R.n==0){ a=k; b=nb; }
        else { u64 d=R.v[--R.n]; a=d+k+1; b=nb; CHK(a);
          while(R.n){ u64 dd=R.v[--R.n]; push(&L,b); b=a; a=dd; } }
      }
    } else {
      if(a==0){
        if(L.n==0){ printf("HALT at macro step %llu E(0,[],R) |R|=%zu\n",n,R.n); return 0; }
        a=L.v[--L.n]; push(&R,0);
      } else if(a==1){
        t=0;
        if(L.n==0){ a=0; b=1; push(&L,0); }
        else { u64 bb=L.v[--L.n]; a=0; b=bb+2; if(L.n==0) push(&L,0); else L.v[L.n-1]++; }
        while(R.n){ u64 dd=R.v[--R.n]; push(&L,b); b=a; a=dd; }
      } else {
        t=0; u64 na=a-2;
        if(L.n==0){ b=0; } else { b=L.v[--L.n]+1; }
        a=na; push(&R,0);
      }
    }
    if(L.n>maxL)maxL=L.n; if(R.n>maxR)maxR=R.n;
    if(rep && n%rep==0){ printf("%llu %c a=%llu b=%llu |L|=%zu |R|=%zu maxL=%zu maxR=%zu maxv=%llu\n",n,t?'E':'D',a,b,L.n,R.n,maxL,maxR,maxv); fflush(stdout);} 
  }
  printf("no halt in %llu steps; maxL=%zu maxR=%zu maxv=%llu\n",N,maxL,maxR,maxv);
}
