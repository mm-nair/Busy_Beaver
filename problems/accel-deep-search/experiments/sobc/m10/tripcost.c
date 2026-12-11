#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2],D[6][2],Nx[6][2];
void parse(const char*s){for(int i=0;i<6;i++)for(int b=0;b<2;b++){const char*t=s+7*i+3*b; if(t[2]=='-'){Nx[i][b]=-1;continue;} W[i][b]=t[0]-'0'; D[i][b]=t[1]=='R'?1:-1; Nx[i][b]=t[2]-'A';}}
int main(int argc,char**argv){
  parse(argv[1]); long long pre=atoll(argv[2]); int nv=atoi(argv[3]);
  long SZ=1L<<27; unsigned char*t=calloc(SZ,1); long pos=SZ/2; int st=0; long lo=pos,hi=pos;
  long long k;
  for(k=0;k<pre;k++){int b=t[pos]; t[pos]=W[st][b]; pos+=D[st][b]; st=Nx[st][b]; if(pos<lo)lo=pos; if(pos>hi)hi=pos;}
  long first=lo; while(t[first]==0) first++; first-=8; long Q=first+160+60;
  long long in=0,out=0; int v=0; long long kstart=-1;
  for(;;k++){
    int b=t[pos]; long p0=pos; t[pos]=W[st][b]; pos+=D[st][b]; st=Nx[st][b]; if(pos>hi)hi=pos;
    if(p0<Q) in++; else out++;
    if(p0==Q&&pos==Q-1&&st==2){
      if(kstart>=0){ printf("visit %d in %lld out %lld hi-Q %ld\n",v,in,out,hi-Q); v++; if(v>=nv) break; }
      else printf("first entry at step %lld hi-Q %ld\n",k+1,hi-Q);
      kstart=k; in=0; out=0;
    }
  }
  return 0;
}
