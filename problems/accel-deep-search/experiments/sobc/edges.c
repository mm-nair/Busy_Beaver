#include <stdio.h>
#include <stdlib.h>
int main(int argc,char**argv){
  char*s=argv[1]; long N=atol(argv[2]); int K=atoi(argv[3]);
  int w[6][2],d[6][2],n[6][2];
  for(int i=0;i<6;i++)for(int b=0;b<2;b++){char*t=s+7*i+3*b; if(t[2]=='-'){n[i][b]=-1;continue;} w[i][b]=t[0]-'0'; d[i][b]=t[1]=='R'?1:-1; n[i][b]=t[2]-'A';}
  int SZ=1<<24; unsigned char*tape=calloc(SZ,1); long pos=SZ/2; int st=0; long lo=pos,hi=pos; long lastL=0,lastR=0; int cntL=0,cntR=0;
  for(long k=0;k<N;k++){
    int b=tape[pos]; if(n[st][b]<0){printf("HALT %ld\n",k);return 0;}
    tape[pos]=w[st][b]; pos+=d[st][b]; st=n[st][b];
    if(pos<lo){lo=pos;cntL++;lastL=k;} if(pos>hi){hi=pos;cntR++;lastR=k;}
  }
  printf("span %ld L-ext %d R-ext %d  ", hi-lo+1, cntL, cntR);
  printf("tape: "); for(long p=lo;p<=hi && p<lo+K;p++) putchar('0'+tape[p]); if(hi-lo+1>K){printf(" ... "); for(long p=hi-K;p<=hi;p++) putchar('0'+tape[p]);} printf("\n");
}
