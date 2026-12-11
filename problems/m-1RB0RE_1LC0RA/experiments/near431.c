#include <stdio.h>
#include <stdlib.h>
#define W 40000000
static unsigned char tape[2*W];
int wr[6][2]={{1,0},{1,0},{0,1},{1,1},{0,0},{1,0}};
int mv[6][2]={{1,1},{-1,1},{-1,-1},{-1,-1},{-1,-1},{-1,0}};
int nx[6][2]={{1,4},{2,0},{3,1},{0,4},{1,5},{3,-1}};
int main(int argc,char**argv){
  long long S=atoll(argv[1]); long long pos=W; int st=0;
  long long cnt[6][8]={{0}};
  for(long long n=0;n<S;n++){
    int b=tape[pos];
    if((st==2||st==5)&&b==0){int k=tape[pos-1]*4+tape[pos-2]*2+tape[pos-3]; cnt[st][k]++;}
    int ns=nx[st][b]; if(ns<0){printf("HALT %lld\n",n);return 0;}
    tape[pos]=wr[st][b]; pos+=mv[st][b]; st=ns;
  }
  for(int s=2;s<6;s+=3) for(int k=0;k<8;k++) printf("%c reading 0, left3 (near->far)=%d%d%d : %lld\n","ABCDEF"[s],(k>>2)&1,(k>>1)&1,k&1,cnt[s][k]);
}
