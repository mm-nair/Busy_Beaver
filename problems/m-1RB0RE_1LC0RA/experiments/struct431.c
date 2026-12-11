#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define W 400000
static unsigned char tape[2*W];
int wr[6][2]={{1,0},{1,0},{0,1},{1,1},{0,0},{1,0}};
int mv[6][2]={{1,1},{-1,1},{-1,-1},{-1,-1},{-1,-1},{-1,0}};
int nx[6][2]={{1,4},{2,0},{3,1},{0,4},{1,5},{3,-1}};
static unsigned char J[100000];
int jl;
void add(const char*s,int rep){for(int r=0;r<rep;r++)for(const char*c=s;*c;c++)J[jl++]=*c-'0';}
int main(int argc,char**argv){
  int trials=atoi(argv[1]); srand(atoi(argv[2]));
  const char* blocks[]={"0","1","01","10","011","0011","0111","00","110","1101","010","0101","100","1000"};
  long long h=0,ne=0;
  for(int k=0;k<trials;k++){
    jl=0; int nb=1+rand()%8;
    for(int b=0;b<nb;b++){int t=rand()%14; int rep=(rand()%3==0)?rand()%60:1+rand()%4; add(blocks[t],rep);}
    int Z=2+rand()%400;
    memset(tape,0,sizeof tape);
    long long p=W; tape[p++]=0; tape[p++]=1; tape[p++]=0; for(int i=0;i<Z;i++)tape[p++]=1;
    tape[p++]=0;
    for(int i=0;i<jl;i++)tape[p++]=J[i];
    long long pos=W,lo=W; int st=0; int res=3;
    for(long long n=0;n<400000000LL;n++){
      int b=tape[pos]; int ns=nx[st][b];
      if(ns<0){res=1;break;}
      tape[pos]=wr[st][b]; pos+=mv[st][b]; st=ns;
      if(pos<lo){lo=pos; if(st==0 && tape[pos+1]==1 && tape[pos+2]==0 && tape[pos+3]==1 && tape[pos+4]==1){res=0;break;}}
    }
    if(res==1){h++; if(h<15){printf("HALT Z=%d J=0",Z);for(int i=0;i<jl&&i<120;i++)putchar('0'+J[i]);putchar('\n');}}
    if(res==3)ne++;
  }
  printf("halts %lld noend %lld of %d\n",h,ne,trials);
}
