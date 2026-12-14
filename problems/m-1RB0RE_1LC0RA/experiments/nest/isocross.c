#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N 400000
static unsigned char tape[N]; static int cross[N];
int wr[6][2]={{1,0},{1,0},{0,1},{1,1},{0,0},{1,0}};
int mv[6][2]={{1,1},{-1,1},{-1,-1},{-1,-1},{-1,-1},{-1,0}};
int nx[6][2]={{1,4},{2,0},{3,1},{0,4},{1,5},{3,-1}};
int main(int argc,char**argv){
  int trials=atoi(argv[1]); srand(atoi(argv[2])); int maxn=atoi(argv[3]); int iso=atoi(argv[4]);
  int worst=0; long halts=0, noret=0;
  for(int t=0;t<trials;t++){
    memset(tape,0,sizeof tape); memset(cross,0,sizeof cross);
    long p=N/4; tape[p]=0;tape[p+1]=1;tape[p+2]=0; long q=p+3; int x=200;
    for(int i=0;i<x-1;i++){tape[q++]=1;tape[q++]=0;} tape[q++]=1;tape[q++]=1;tape[q++]=0;
    long j0=q; int n=1+rand()%maxn; int prevsmall=0;
    for(int k=0;k<n;k++){ int m; if(!prevsmall && rand()%3==0){ m=rand()%5; prevsmall=iso; } else { m=5+rand()%6; prevsmall=0; } if(k==0) m=rand()%12;
      for(int i=0;i<m;i++){tape[q++]=1;tape[q++]=0;} tape[q++]=1;tape[q++]=1;tape[q++]=0; }
    int Xm=rand()%6, Xj=(int[]){0,3,4,5,7}[rand()%5]; for(int i=0;i<Xm;i++){tape[q++]=1;tape[q++]=0;} for(int i=0;i<Xj;i++)tape[q++]=1; tape[q++]=0;
    long pos=p,lo=p; int st=0,mc=0,ret=0;
    for(long s=0;s<200000000L;s++){ int b=tape[pos]; int ns=nx[st][b]; if(ns<0){halts++;break;} tape[pos]=wr[st][b]; long np=pos+mv[st][b]; long e=np>pos?pos:np; cross[e]++; if(e>=j0&&cross[e]>mc)mc=cross[e]; pos=np; st=ns;
      if(pos<lo){lo=pos; if(st==0&&tape[pos+1]==1&&tape[pos+2]==0&&s>3){ret=1;break;}}}
    if(!ret) noret++; if(mc>worst){worst=mc;}
  }
  printf("maxn %d iso %d: worst junk crossing %d halts %ld noret %ld\n",maxn,iso,worst,halts,noret);
}
