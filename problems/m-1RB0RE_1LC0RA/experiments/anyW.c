#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define W 400000
static unsigned char tape[2*W];
int wr[6][2]={{1,0},{1,0},{0,1},{1,1},{0,0},{1,0}};
int mv[6][2]={{1,1},{-1,1},{-1,-1},{-1,-1},{-1,-1},{-1,0}};
int nx[6][2]={{1,4},{2,0},{3,1},{0,4},{1,5},{3,-1}};
int main(int argc,char**argv){
  int trials=atoi(argv[1]); srand(atoi(argv[2]));
  long long halts=0,noret=0;
  for(int t=0;t<trials;t++){
    long long p=W; tape[p++]=0; tape[p++]=1; tape[p++]=0;
    int len=rand()%300; int dens=rand()%100;
    for(int i=0;i<len;i++) tape[p++]=(rand()%100)<dens;
    long long hi=p+5, pos=W, lo=W; int st=0; int ret=0, halted=0;
    for(long long n=0;n<300000000LL;n++){
      int b=tape[pos]; int ns=nx[st][b]; if(ns<0){halted=1;break;}
      tape[pos]=wr[st][b]; pos+=mv[st][b]; st=ns; if(pos>hi)hi=pos;
      if(pos<lo){lo=pos; if(st==0&&tape[pos+1]==1&&tape[pos+2]==0&&n>3){ret=1;break;}}
    }
    if(halted){halts++; if(halts<5){printf("HALT W=");for(long long q=W+3;q<W+3+len&&q<W+60;q++)putchar('0'+0);printf("\n");}}
    if(!ret&&!halted) noret++;
    memset(tape+lo-5,0,hi-lo+20);
  }
  printf("trials %d halts %lld noreturn %lld\n",trials,halts,noret);
}
