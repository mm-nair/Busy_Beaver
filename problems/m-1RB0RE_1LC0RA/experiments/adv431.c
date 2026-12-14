#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define W 3000000
static unsigned char tape[2*W];
int wr[6][2]={{1,0},{1,0},{0,1},{1,1},{0,0},{1,0}};
int mv[6][2]={{1,1},{-1,1},{-1,-1},{-1,-1},{-1,-1},{-1,0}};
int nx[6][2]={{1,4},{2,0},{3,1},{0,4},{1,5},{3,-1}};
int main(int argc,char**argv){
  int trials=atoi(argv[1]); srand(atoi(argv[2])); int cycles=atoi(argv[3]); long long maxsteps=atoll(argv[4]);
  long long halts=0, done=0;
  for(int t=0;t<trials;t++){
    long long p=W; tape[p++]=0; tape[p++]=1; tape[p++]=0; int Z=2+rand()%60; for(int i=0;i<Z;i++)tape[p++]=1;
    int mode=rand()%3; int nseg=1+rand()%30;
    for(int s=0;s<nseg;s++){
      tape[p++]=0;
      int a = mode==0 ? 1+rand()%4 : (mode==1 ? 1+rand()%9 : 1+rand()%3);
      for(int i=0;i<a;i++){tape[p++]=1;tape[p++]=0;}
      int k = (rand()%3==0)? 1+rand()%5 : 1;
      for(int i=0;i<k;i++) tape[p++]=1;
      if(rand()%4==0){int r=rand()%6; for(int i=0;i<r;i++) tape[p++]=rand()%2;}
    }
    long long hiw=p+10; long long pos=W,lo=W; int st=0; int cyc=0; int halted=0; long long hi=hiw;
    for(long long n=0;n<maxsteps;n++){
      int b=tape[pos]; int ns=nx[st][b]; if(ns<0){halted=1;break;}
      tape[pos]=wr[st][b]; pos+=mv[st][b]; st=ns; if(pos>hi)hi=pos;
      if(pos<10||pos>2*W-10) break;
      if(pos<lo){lo=pos; if(st==0&&tape[pos+1]==1&&tape[pos+2]==0&&tape[pos+3]==1&&tape[pos+4]==1){cyc++; if(cyc>=cycles){done++;break;}}}
    }
    memset(tape+lo-5,0,(hi+10)-(lo-5));
    if(halted){halts++; if(halts<5) printf("HALT trial %d\n",t);}
  }
  printf("trials %d completed %lld halts %lld\n",trials,done,halts);
}
