#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned long long u64;
typedef struct { u64 *v; size_t n, cap; } stk;
static void push(stk *s, u64 x){ if(s->n==s->cap){ s->cap=s->cap?s->cap*2:1024; s->v=realloc(s->v,s->cap*8);} s->v[s->n++]=x; }
#define CHK(x) do{ if((x) > (1ULL<<62)) { fprintf(stderr,"overflow at step %llu\n",n); exit(2);} }while(0)
int main(int argc,char**argv){
  u64 N=strtoull(argv[1],0,10), rep=strtoull(argv[2],0,10);
  stk L={0},R={0}; int t=1; u64 a=1,b=0,r=0; u64 n;
  u64 maxL=0,maxR=0,maxv=0;
  for(n=0;n<N;n++){
    if(t==0){
      if(a==0){
        if(b==0){ printf("HALT at macro step %llu  C(0,0) |L|=%zu r=%llu |R|=%zu\n",n,L.n,r,R.n); return 0; }
        u64 bb=b-1;
        if(bb%2==0){ t=1; a=bb+3; if(L.n){ b=L.v[--L.n]+1; } else b=0; }
        else { push(&R,r+1); t=0; a=2*(bb/2); if(L.n){ b=L.v[--L.n]+1; } else b=0; r=0; }
      } else { push(&R,r); t=1; a=a-1; r=0; }
    } else {
      u64 ap=a+2*(r/2); CHK(ap);
      if(r%2==0){
        if(R.n==0){ t=0; a=ap+2; r=0; }
        else if(R.v[R.n-1]==0){
          if(R.n==1){ R.n--; t=1; a=0; b=b+1; r=ap; }
          else { R.n--; u64 e=R.v[--R.n];
            if(ap%2==0){ t=1; a=ap+3; b=b+1; r=e; }
            else { push(&R,e+1); t=0; a=2*(ap/2); b=b+1; r=0; } }
        } else { R.v[R.n-1]--; t=1; a=0; b=b+1; r=ap; }
      } else {
        if(R.n==0){ push(&R,0); t=0; a=ap; r=0; }
        else { u64 e=R.v[--R.n]; push(&L,b); t=1; a=0; b=ap+1; r=e; }
      }
    }
    if(L.n>maxL)maxL=L.n; if(R.n>maxR)maxR=R.n; if(a>maxv)maxv=a; if(b>maxv)maxv=b; if(r>maxv)maxv=r;
    if(rep && n%rep==0){ printf("%llu %c a=%llu b=%llu |L|=%zu r=%llu |R|=%zu maxL=%llu maxR=%llu maxv=%llu\n",n,t?'F':'C',a,b,L.n,r,R.n,maxL,maxR,maxv); fflush(stdout);} 
  }
  printf("no halt in %llu steps; maxL=%llu maxR=%llu maxv=%llu\n",N,maxL,maxR,maxv);
}
