#include <stdio.h>
#include <stdlib.h>
#define W 40000000
static unsigned char tape[2*W];
int wr[6][2]={{1,0},{1,0},{0,1},{1,1},{0,0},{1,0}};
int mv[6][2]={{1,1},{-1,1},{-1,-1},{-1,-1},{-1,-1},{-1,0}};
int nx[6][2]={{1,4},{2,0},{3,1},{0,4},{1,5},{3,-1}};
int main(int argc,char**argv){
  long long S=atoll(argv[1]); int every=atoi(argv[2]); int k=atoi(argv[3]);
  long long pos=W,lo=W,hi=W; int st=0;
  static long long cL[1<<12],cR[1<<12];
  for(long long n=0;n<S;n++){
    if(n%every==0){
      long long first=lo; while(first<pos&&tape[first]==0)first++;
      for(long long p=first;p+k<=pos;p++){int v=0;for(int i=0;i<k;i++)v=v*2+tape[p+i];cL[v]++;}
      long long last=hi; while(last>pos&&tape[last]==0)last--;
      for(long long p=pos+1;p+k-1<=last;p++){int v=0;for(int i=0;i<k;i++)v=v*2+tape[p+i];cR[v]++;}
    }
    int b=tape[pos]; int ns=nx[st][b]; if(ns<0){printf("HALT\n");return 0;}
    tape[pos]=wr[st][b]; pos+=mv[st][b]; st=ns; if(pos<lo)lo=pos; if(pos>hi)hi=pos;
  }
  printf("left %d-grams (from first 1, left to right):",k); for(int v=0;v<(1<<k);v++) if(cL[v]){printf(" ");for(int i=k-1;i>=0;i--)putchar('0'+((v>>i)&1));} printf("\n");
  printf("missing left:"); for(int v=0;v<(1<<k);v++) if(!cL[v]){printf(" ");for(int i=k-1;i>=0;i--)putchar('0'+((v>>i)&1));} printf("\n");
  printf("right %d-grams (head side first, up to last 1):",k); for(int v=0;v<(1<<k);v++) if(cR[v]){printf(" ");for(int i=k-1;i>=0;i--)putchar('0'+((v>>i)&1));} printf("\n");
  printf("missing right:"); for(int v=0;v<(1<<k);v++) if(!cR[v]){printf(" ");for(int i=k-1;i>=0;i--)putchar('0'+((v>>i)&1));} printf("\n");
}
