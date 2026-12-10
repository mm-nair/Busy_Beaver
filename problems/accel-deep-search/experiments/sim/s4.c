#include "common.h"
static stk L={0},R={0};
static void bh(stk*s,u64 k){ if(k==0)return; if(s->n==0) push(s,k-1); else s->v[s->n-1]+=k; }
int main(int argc,char**argv){
  u64 N=strtoull(argv[1],0,10); u64 n=0; u64 a=0; push(&L,0); push(&R,1);
  u64 exposures=0;
  for(n=0;n<N;n++){
    if(a>=2){ u64 q=a/2; a-=2*q; bh(&L,q); bh(&R,q); n+=q-1; continue; }
    if(a==1){
      if(L.n==0){ printf("HALT at ~step %llu (C(1,[],R))\n",n); return 0; }
      u64 b=L.v[--L.n]; a=b+1; push(&R,0);
      if(L.n==0){ exposures++; printf("EXPOSE n=%llu a=%llu |R|=%zu\n",n,a,R.n); fflush(stdout);} 
      continue;
    }
    if(L.n==0){ printf("HALT at step %llu (C(0,[],R))\n",n); return 0; }
    u64 b=L.v[--L.n]; bh(&R,2);
    u64 cur=b;
    while(R.n){ u64 d=R.v[--R.n]; push(&L,cur); cur=d; }
    a=cur; push(&R,0);
    if(L.n>maxL)maxL=L.n;
  }
  printf("no halt by step %llu, exposures=%llu maxL=%zu\n",N,exposures,maxL);
}
