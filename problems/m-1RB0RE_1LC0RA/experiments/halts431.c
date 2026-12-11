#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define W 200000
static unsigned char tape[2*W];
int wr[6][2]={{1,0},{1,0},{0,1},{1,1},{0,0},{1,0}};
int mv[6][2]={{1,1},{-1,1},{-1,-1},{-1,-1},{-1,-1},{-1,0}};
int nx[6][2]={{1,4},{2,0},{3,1},{0,4},{1,5},{3,-1}};
int run(int Y,int J,int jl,long long maxs){
  memset(tape,0,sizeof tape);
  long long p=W; tape[p++]=0; for(int i=0;i<6;i++){tape[p++]=1;tape[p++]=0;}
  for(int i=0;i<Y;i++)tape[p++]=1;
  for(int i=jl-1;i>=0;i--)tape[p++]=(J>>i)&1;
  long long pos=W,lo=W; int st=0;
  for(long long n=0;n<maxs;n++){
    int b=tape[pos]; int ns=nx[st][b];
    if(ns<0) return 1;
    tape[pos]=wr[st][b]; pos+=mv[st][b]; st=ns;
    if(pos<10||pos>2*W-10) return 2;
    if(pos<lo){lo=pos; if(st==0 && tape[pos+1]==1 && tape[pos+2]==0 && tape[pos+3]==1 && tape[pos+4]==1){ if(getenv("DBG")){long long q=pos+3,c=0;while(tape[q]==1){c++;q++;} printf("cycle n=%lld Z=%lld\n",n,c);} return 0;}}
  }
  return 3;
}
int main(int argc,char**argv){
  int L=atoi(argv[1]); int Ylo=atoi(argv[2]),Yhi=atoi(argv[3]);
  long long halts=0,timeouts=0;
  for(int jl=0;jl<=L;jl++) for(int J=0;J<(1<<jl);J++){
    for(int Y=Ylo;Y<=Yhi;Y++){
      int r=run(Y,J,jl,20000000LL);
      if(r==1){halts++; if(halts<40){printf("HALT Y=%d J=",Y);for(int i=jl-1;i>=0;i--)putchar('0'+((J>>i)&1));putchar('\n');}}
      if(r==3)timeouts++;
    }
  }
  printf("halts %lld timeouts %lld\n",halts,timeouts);
}
