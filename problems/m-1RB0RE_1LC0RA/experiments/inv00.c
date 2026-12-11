#include <stdio.h>
#include <stdlib.h>
#define W 4000000
static unsigned char tape[2*W];
int wr[6][2]={{1,0},{1,0},{0,1},{1,1},{0,0},{1,0}};
int mv[6][2]={{1,1},{-1,1},{-1,-1},{-1,-1},{-1,-1},{-1,0}};
int nx[6][2]={{1,4},{2,0},{3,1},{0,4},{1,5},{3,-1}};
int main(int argc,char**argv){
  long long S=atoll(argv[1]); long long pos=W,lo=W,hi=W; int st=0;
  long long viol[6][2]={{0}}; long long mind[6][2];
  for(int s=0;s<6;s++)for(int b=0;b<2;b++)mind[s][b]=1<<30;
  long long maxd[6][2]={{0}};
  for(long long n=0;n<S;n++){
    long long last=hi; while(last>pos && tape[last]==0) last--;
    int b=tape[pos];
    for(long long p=pos+1;p+1<last;p++) if(!tape[p]&&!tape[p+1]){ viol[st][b]++; if(p-pos>maxd[st][b])maxd[st][b]=p-pos; break;}
    int ns=nx[st][b]; if(ns<0){printf("HALT\n");return 0;}
    tape[pos]=wr[st][b]; pos+=mv[st][b]; st=ns; if(pos<lo)lo=pos; if(pos>hi)hi=pos;
  }
  for(int s=0;s<6;s++)for(int b=0;b<2;b++) printf("%c%d: steps with 00 on right %lld, max first-dist %lld\n","ABCDEF"[s],b,viol[s][b],maxd[s][b]);
}
