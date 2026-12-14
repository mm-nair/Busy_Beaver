#include <stdio.h>
#include <stdlib.h>
#define W 40000000
static unsigned char tape[2*W];
int wr[6][2]={{1,0},{1,0},{0,1},{1,1},{0,0},{1,0}};
int mv[6][2]={{1,1},{-1,1},{-1,-1},{-1,-1},{-1,-1},{-1,0}};
int nx[6][2]={{1,4},{2,0},{3,1},{0,4},{1,5},{3,-1}};
long long pos=W;
long long c11=0;
int is11(long long p){return tape[p]&&tape[p+1];}
int main(int argc,char**argv){
  long long S=atoll(argv[1]); int st=0; long long viol=0, first=-1;
  long long hist[6][2][8]={{{0}}};
  for(long long n=0;n<S;n++){
    if(c11>0){viol++; if(first<0){first=n;}}
    int b=tape[pos];
    hist[st][b][tape[pos-1]*4+tape[pos+1]*2+tape[pos+2]]++;
    int ns=nx[st][b]; if(ns<0){printf("HALT\n");return 0;}
    long long p=pos;
    if(mv[st][b]==1){
      tape[p]=wr[st][b];
      if(is11(p-1)) c11++;
      pos++;
    } else {
      if(is11(p-2)) c11--;
      tape[p]=wr[st][b];
      pos--;
    }
    st=ns;
  }
  printf("steps with 11 strictly left of head: %lld first at %lld\n",viol,first);
}
