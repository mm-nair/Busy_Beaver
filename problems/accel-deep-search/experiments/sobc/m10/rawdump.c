#include <stdio.h>
#include <stdlib.h>
int main(int argc,char**argv){
  const char*s=argv[1]; unsigned long long N=strtoull(argv[2],0,10);
  int w[6][2],d[6][2],n[6][2];
  for(int i=0;i<6;i++)for(int b=0;b<2;b++){const char*t=s+7*i+3*b; if(t[2]=='-'){n[i][b]=-1;continue;} w[i][b]=t[0]-'0'; d[i][b]=t[1]=='R'?1:-1; n[i][b]=t[2]-'A';}
  long SZ=1L<<28; unsigned char*t=calloc(SZ,1); long pos=SZ/2; int st=0; long lo=pos,hi=pos;
  for(unsigned long long k=0;k<N;k++){int b=t[pos]; if(n[st][b]<0){printf("HALT\n");return 0;} t[pos]=w[st][b]; pos+=d[st][b]; st=n[st][b]; if(pos<lo)lo=pos; if(pos>hi)hi=pos;}
  long a=lo; while(a<hi&&t[a]==0)a++; long e=hi; while(e>a&&t[e]==0)e--;
  for(long i=a;i<=e;i++) putchar('0'+t[i]); printf(" %d %ld\n",st,pos-a);
  return 0;
}
