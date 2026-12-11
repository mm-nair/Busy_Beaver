#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N 400000
static unsigned char tape[N]; static int cross[N];
int wr[6][2]={{1,0},{1,0},{0,1},{1,1},{0,0},{1,0}};
int mv[6][2]={{1,1},{-1,1},{-1,-1},{-1,-1},{-1,-1},{-1,0}};
int nx[6][2]={{1,4},{2,0},{3,1},{0,4},{1,5},{3,-1}};
int main(int argc,char**argv){
  int x=atoi(argv[1]), m=atoi(argv[2]), n=atoi(argv[3]), front=atoi(argv[4]);
  memset(tape,0,sizeof tape); memset(cross,0,sizeof cross);
  long p=N/4; tape[p]=0;tape[p+1]=1;tape[p+2]=0; long q=p+3;
  for(int i=0;i<x-1;i++){tape[q++]=1;tape[q++]=0;} tape[q++]=1;tape[q++]=1;tape[q++]=0;
  for(int i=0;i<front;i++){tape[q++]=1;tape[q++]=0;} tape[q++]=1;tape[q++]=1;tape[q++]=0;
  for(int k=0;k<n;k++){ for(int i=0;i<m;i++){tape[q++]=1;tape[q++]=0;} tape[q++]=1;tape[q++]=1;tape[q++]=0; }
  for(int i=0;i<4;i++)tape[q++]=1;
  long junk0=p+3+2*(x-1)+3;
  long pos=p,lo=p,hi=q; int st=0,mc=0; long long steps=0; int ret=0;
  for(long long t=0;t<500000000LL;t++){
    int b=tape[pos]; int ns=nx[st][b]; if(ns<0){printf("HALT\n");return 0;}
    tape[pos]=wr[st][b]; long np=pos+mv[st][b]; long e=np>pos?pos:np; cross[e]++; if(e>=junk0 && cross[e]>mc)mc=cross[e]; pos=np; st=ns; if(pos>hi)hi=pos; steps=t;
    if(pos<lo){lo=pos; if(st==0&&tape[pos+1]==1&&tape[pos+2]==0&&t>3){ret=1;break;}}
  }
  int mx=0; for(long i=p;i<junk0;i++) if(cross[i]>mx) mx=cross[i];
  printf("x=%d m=%d n=%d front=%d ret=%d steps=%lld maxcross_junk=%d maxcross_xregion=%d\n",x,m,n,front,ret,steps,mc,mx);
}
