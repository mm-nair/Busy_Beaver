#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define W 400000
static unsigned char tape[2*W];
int wr[6][2]={{1,0},{1,0},{0,1},{1,1},{0,0},{1,0}};
int mv[6][2]={{1,1},{-1,1},{-1,-1},{-1,-1},{-1,-1},{-1,0}};
int nx[6][2]={{1,4},{2,0},{3,1},{0,4},{1,5},{3,-1}};
static unsigned char J[100000];
int run(int Y,int jl,long long maxs,long long*np){
  memset(tape,0,sizeof tape);
  long long p=W; tape[p++]=0; for(int i=0;i<6;i++){tape[p++]=1;tape[p++]=0;}
  for(int i=0;i<Y;i++)tape[p++]=1;
  for(int i=0;i<jl;i++)tape[p++]=J[i];
  long long pos=W,lo=W; int st=0;
  for(long long n=0;n<maxs;n++){
    int b=tape[pos]; int ns=nx[st][b];
    if(ns<0){*np=n;return 1;}
    tape[pos]=wr[st][b]; pos+=mv[st][b]; st=ns;
    if(pos<10||pos>2*W-10) return 2;
    if(pos<lo){lo=pos; if(st==0 && tape[pos+1]==1 && tape[pos+2]==0 && tape[pos+3]==1 && tape[pos+4]==1){*np=n;return 0;}}
  }
  return 3;
}
int main(int argc,char**argv){
  int trials=atoi(argv[1]); srand(atoi(argv[2]));
  long long h=0,t=0,o=0;
  for(int k=0;k<trials;k++){
    int Y=rand()%300; int jl=1+rand()%400; int dens=rand()%100;
    for(int i=0;i<jl;i++) J[i]=(rand()%100)<dens;
    long long n; int r=run(Y,jl,200000000LL,&n);
    if(r==1){h++; if(h<20){printf("HALT Y=%d jl=%d dens=%d n=%lld J=",Y,jl,dens,n);for(int i=0;i<jl&&i<80;i++)putchar('0'+J[i]);putchar('\n');}}
    if(r==3)t++; if(r==2)o++;
  }
  printf("halts %lld timeouts %lld out %lld of %d\n",h,t,o,trials);
}
