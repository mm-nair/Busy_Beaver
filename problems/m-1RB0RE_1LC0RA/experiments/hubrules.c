#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define W 200000
static unsigned char tape[2*W];
int wr[6][2]={{1,0},{1,0},{0,1},{1,1},{0,0},{1,0}};
int mv[6][2]={{1,1},{-1,1},{-1,-1},{-1,-1},{-1,-1},{-1,0}};
int nx[6][2]={{1,4},{2,0},{3,1},{0,4},{1,5},{3,-1}};
int parse(long long pos,long long hi,int*x,int*y,char*w){
  long long p=pos+1; int xx=0;
  while(p+1<=hi && tape[p]==1 && tape[p+1]==0){xx++;p+=2;}
  int yy=0; while(p<=hi && tape[p]==1){yy++;p++;}
  long long last=hi; while(last>=p && tape[last]==0) last--;
  int k=0; for(long long q=p;q<=last && k<60;q++) w[k++]='0'+tape[q]; w[k]=0;
  *x=xx;*y=yy; return 1;
}
int main(int argc,char**argv){
  int trials=atoi(argv[1]); srand(atoi(argv[2]));
  for(int t=0;t<trials;t++){
    memset(tape,0,sizeof tape);
    long long p=W; tape[p++]=0; int x0=1+rand()%8; for(int i=0;i<x0;i++){tape[p++]=1;tape[p++]=0;}
    int y0=rand()%4; for(int i=0;i<y0;i++)tape[p++]=1;
    int jl=rand()%14; for(int i=0;i<jl;i++){int b=rand()%3; if(b==0){tape[p++]=0;tape[p++]=1;} else tape[p++]=1;}
    long long hi=p, pos=W, lo=W; int st=0; int px=-1,py=-1; char pw[64]="",w[64];
    for(long long n=0;n<20000000LL;n++){
      int b=tape[pos]; int ns=nx[st][b]; if(ns<0){printf("HALT\n");return 0;}
      tape[pos]=wr[st][b]; pos+=mv[st][b]; st=ns; if(pos>hi)hi=pos;
      if(pos<lo){ lo=pos; if(st==0){ int x,y; parse(pos,hi,&x,&y,w);
          if(px>=0) printf("%d %d %s -> %d %d %s\n",px,py,pw,x,y,w);
          px=x;py=y;strcpy(pw,w);
          if(y>=6 && n>0) break; } }
    }
  }
}
