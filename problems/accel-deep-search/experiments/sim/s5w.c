#include "common.h"
static stk L={0},R={0}; static u64 a,b,d,n; static u64 cnt[16]; static int last=-1; static u64 trans[16][16];
static u64 bump1(){ if(R.n==0) return 0; return R.v[--R.n]+1; }
static u64 bump2(){ if(L.n==0) return 1; return L.v[--L.n]+2; }
static void stepZero(u64 bb,u64 dd,int base){ u64 c=bump2();
  if(bb==0){ cnt[base]++; u64 r=bump1(); a=dd+1; b=c; d=r; }
  else if(bb==1){ cnt[base+1]++; a=0; b=c; d=dd+1; }
  else { cnt[base+2]++; a=bb-2; b=c; d=0; push(&R,dd); } }
static void stepOne(u64 bb){
  if(R.n==0){ cnt[6]++; a=0; b=bb+5; d=0; return; }
  u64 r0=R.v[--R.n];
  if(r0==0){ if(R.n==0){ cnt[6]++; a=0; b=bb+5; d=0; return; }
    cnt[7]++; u64 r2=R.v[--R.n]; u64 r=bump1(); a=r2+1; b=bb+5; d=r; }
  else { cnt[8]++; u64 r=bump1(); a=r0-1; b=bb+5; d=r; } }
int main(int argc,char**argv){
  u64 N=strtoull(argv[1],0,10); a=0;b=0;d=0;
  u64 W=strtoull(argv[2],0,10);
  for(n=0;n<N;n++){
    if(n>=W && n<W+40){ printf("%llu a=%llu b=%llu d=%llu L=[",n,a,b,d); for(size_t i=L.n;i>0;i--) printf("%llu ",L.v[i-1]); printf("] R=["); for(size_t i=R.n;i>0;i--) printf("%llu ",R.v[i-1]); printf("]\n"); }
    if(d==0){ u64 q=a/3, am=a%3; u64 b1=b+2*q;
      if(q){ if(R.n==0) push(&R,q-1); else R.v[R.n-1]+=q; }
      if(am==0) stepZero(b1,0,0);
      else if(am==1) stepOne(b1);
      else { cnt[9]++; u64 r=bump1(); a=0; b=b1+2; d=r+1; }
    } else {
      if(a==0) stepZero(b,d,3);
      else if(a==1){ printf("HALT\n"); return 0; }
      else { cnt[10]++; u64 r=bump1(); push(&L,b); u64 na=d, nb=a-1; a=na; b=nb; d=r; }
    }
  }
  const char*nm[]={"d0:a%3=0,b1=0","d0:a%3=0,b1=1","d0:a%3=0,b1>=2","d>0,a=0,b=0","d>0,a=0,b=1","d>0,a=0,b>=2","one:R empty/[0]","one:0::r2","one:e+1","d0:a%3=2","d>0,a>=2"};
  for(int i=0;i<11;i++) printf("%-18s %llu\n",nm[i],cnt[i]);
}
