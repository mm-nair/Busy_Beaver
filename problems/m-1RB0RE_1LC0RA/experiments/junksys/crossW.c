#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N 400000
static unsigned char tape[N];
static int cross[N];
int wr[6][2]={{1,0},{1,0},{0,1},{1,1},{0,0},{1,0}};
int mv[6][2]={{1,1},{-1,1},{-1,-1},{-1,-1},{-1,-1},{-1,0}};
int nx[6][2]={{1,4},{2,0},{3,1},{0,4},{1,5},{3,-1}};
int main(int argc,char**argv){
  char*W=argv[1]; long p=N/2; tape[p]=0;tape[p+1]=1;tape[p+2]=0; long L=strlen(W); for(long i=0;i<L;i++) tape[p+3+i]=W[i]-'0';
  long pos=p, lo=p; int st=0, mc=0; long long n;
  for(n=0;n<100000000LL;n++){
    int b=tape[pos]; int nst=nx[st][b]; if(nst<0){printf("HALT\n");return 0;}
    tape[pos]=wr[st][b]; long np=pos+mv[st][b]; long e=np>pos?pos:np; cross[e]++; if(cross[e]>mc)mc=cross[e]; pos=np; st=nst;
    if(pos<lo){lo=pos; if(st==0&&tape[pos+1]==1&&tape[pos+2]==0&&n>3) break;}
  }
  printf("steps %lld maxcross %d\n",n,mc);
}
