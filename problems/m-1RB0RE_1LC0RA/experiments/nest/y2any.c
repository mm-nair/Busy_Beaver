#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N 400000
static unsigned char tape[N];
int wr[6][2]={{1,0},{1,0},{0,1},{1,1},{0,0},{1,0}};
int mv[6][2]={{1,1},{-1,1},{-1,-1},{-1,-1},{-1,-1},{-1,0}};
int nx[6][2]={{1,4},{2,0},{3,1},{0,4},{1,5},{3,-1}};
int main(int argc,char**argv){
  int trials=atoi(argv[1]); srand(atoi(argv[2])); int xmin=atoi(argv[3]); int ymode=atoi(argv[4]);
  int halts=0,noret=0; long maxreach=0;
  for(int t=0;t<trials;t++){
    memset(tape,0,sizeof tape);
    long p=N/2; tape[p]=0;tape[p+1]=1;tape[p+2]=0; long q=p+3;
    int x=xmin-1+rand()%20; int y=ymode>=0?ymode:rand()%3;
    for(int i=0;i<x;i++){tape[q++]=1;tape[q++]=0;} for(int i=0;i<y;i++)tape[q++]=1; tape[q++]=0;
    long js=q; int len=rand()%300, dens=rand()%100; for(int i=0;i<len;i++) tape[q++]=(rand()%100)<dens;
    long pos=p,lo=p,hi=p; int st=0,ret=0;
    for(long long n=0;n<100000000LL;n++){
      int b=tape[pos]; int ns=nx[st][b]; if(ns<0){halts++;break;}
      tape[pos]=wr[st][b]; pos+=mv[st][b]; st=ns; if(pos>hi)hi=pos;
      if(pos<lo){lo=pos; if(st==0&&tape[pos+1]==1&&tape[pos+2]==0&&n>3){ret=1;break;}}
    }
    if(!ret) noret++;
    if(hi-js>maxreach) maxreach=hi-js;
  }
  printf("trials %d halts %d noret %d max reach into junk %ld\n",trials,halts,noret,maxreach);
}
