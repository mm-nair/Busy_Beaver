#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define W 400000
static unsigned char tape[2*W];
int wr[6][2]={{1,0},{1,0},{0,1},{1,1},{0,0},{1,0}};
int mv[6][2]={{1,1},{-1,1},{-1,-1},{-1,-1},{-1,-1},{-1,0}};
int nx[6][2]={{1,4},{2,0},{3,1},{0,4},{1,5},{3,-1}};
static unsigned char J[100000];
int main(int argc,char**argv){
  int trials=atoi(argv[1]); srand(atoi(argv[2])); int Ymax=atoi(argv[3]);
  int maxd=-1000; int hist[64]={0};
  for(int k=0;k<trials;k++){
    int Z=2+rand()%Ymax; int jl=200; int dens=rand()%100;
    for(int i=0;i<jl;i++) J[i]=(rand()%100)<dens;
    J[0]=0;
    memset(tape,0,sizeof tape);
    long long p=W; tape[p++]=0; tape[p++]=1; tape[p++]=0; for(int i=0;i<Z;i++)tape[p++]=1;
    long long js=p; for(int i=0;i<jl;i++)tape[p++]=J[i];
    long long pos=W,lo=W,hi=W; int st=0; int halted=0,ok=0;
    for(long long n=0;n<400000000LL;n++){
      int b=tape[pos]; int ns=nx[st][b];
      if(ns<0){halted=1;break;}
      tape[pos]=wr[st][b]; pos+=mv[st][b]; st=ns;
      if(pos>hi)hi=pos;
      if(pos<lo){lo=pos; if(st==0 && tape[pos+1]==1 && tape[pos+2]==0 && tape[pos+3]==1 && tape[pos+4]==1){ok=1;break;}}
    }
    int d=(int)(hi-js);
    if(halted) printf("HALT Z=%d\n",Z);
    if(!ok&&!halted) printf("NOEND Z=%d\n",Z);
    if(d>maxd){maxd=d; printf("new max depth %d at Z=%d dens=%d J=",d,Z,dens); for(int i=0;i<30;i++)putchar('0'+J[i]); putchar('\n');}
    if(d>=0&&d<64)hist[d]++;
  }
  printf("maxdepth %d\n",maxd);
  for(int i=0;i<64;i++) if(hist[i]) printf("depth %d: %d\n",i,hist[i]);
}
