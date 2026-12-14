#include "common.h"
int main(int argc,char**argv){
  u64 N=strtoull(argv[1],0,10);
  stk L={0},R={0}; int t=1; u64 a=1,b=0,r=0; u64 n;
  u64 hist_emptyL_C0[64]={0}; u64 hist_emptyL_F[8][8]={0}; u64 cnt=0;
  for(n=0;n<N;n++){
    if(L.n==0){
      if(t==0 && a==0){ u64 bb=b<63?b:63; hist_emptyL_C0[bb]++; }
      if(t==1){ hist_emptyL_F[a<7?a:7][b<7?b:7]++; }
    }
    if(t==0){
      if(a==0){
        if(b==0){ printf("HALT at macro step %llu\n",n); return 0; }
        u64 bb=b-1;
        if(bb%2==0){ t=1; a=bb+3; if(L.n){ b=L.v[--L.n]+1; } else b=0; }
        else { push(&R,r+1); t=0; a=2*(bb/2); if(L.n){ b=L.v[--L.n]+1; } else b=0; r=0; }
      } else { push(&R,r); t=1; a=a-1; r=0; }
    } else {
      u64 ap=a+2*(r/2);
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
  }
  printf("C(0,b) with L empty, b histogram:\n"); for(int i=0;i<64;i++) if(hist_emptyL_C0[i]) printf(" b=%d:%llu",i,hist_emptyL_C0[i]); printf("\n");
  printf("F(a,b) with L empty (a,b<7):\n"); for(int i=0;i<8;i++){ for(int j=0;j<8;j++) printf("%8llu",hist_emptyL_F[i][j]); printf("\n"); }
}
