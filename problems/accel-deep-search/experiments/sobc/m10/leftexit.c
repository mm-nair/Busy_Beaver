#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2],D[6][2],Nx[6][2];
void parse(const char*s){for(int i=0;i<6;i++)for(int b=0;b<2;b++){const char*t=s+7*i+3*b; if(t[2]=='-'){Nx[i][b]=-1;continue;} W[i][b]=t[0]-'0'; D[i][b]=t[1]=='R'?1:-1; Nx[i][b]=t[2]-'A';}}
#define LW 160
#define GROW 4000
#define PAD 60
int main(int argc,char**argv){
  parse(argv[1]); long long pre=atoll(argv[2]); long long maxv=atoll(argv[3]);
  long SZ=1L<<27; unsigned char*t=calloc(SZ,1); long pos=SZ/2; int st=0; long lo=pos;
  for(long long k=0;k<pre;k++){int b=t[pos]; t[pos]=W[st][b]; pos+=D[st][b]; st=Nx[st][b]; if(pos<lo)lo=pos;}
  long first=lo; while(t[first]==0) first++; first-=8;
  long Q=first+LW+PAD;
  static unsigned char LL[GROW+LW+PAD]; unsigned char *L=LL+GROW; unsigned char padpat[PAD];
  while(1){ int b=t[pos]; long p0=pos; t[pos]=W[st][b]; pos+=D[st][b]; st=Nx[st][b]; if(p0==Q&&pos==Q-1&&st==2) break; }
  memcpy(L,t+first,LW+PAD); memcpy(padpat,t+first+LW,PAD);
  unsigned char save[LW]; memcpy(save,L,LW); long long power=1, lam=1; long long totalsteps=0;
  int minp=0;
  for(long long v=1; v<=maxv; v++){
    memcpy(L+LW,padpat,PAD);
    long p=LW+PAD-1; int s=2;
    int lastcross=-1;
    while(p<LW+PAD){ int b=L[p]; if(Nx[s][b]<0){printf("HALT in left region at visit %lld cell %ld\n",v,p);return 0;} L[p]=W[s][b]; p+=D[s][b]; s=Nx[s][b]; totalsteps++; if(p==LW+PAD) lastcross=s; if(p<minp){minp=p; printf("grow to %d at visit %lld steps %lld\n",-p,v,totalsteps); fflush(stdout); if(p<=-GROW+2){printf("out of room\n");return 0;}} }
    { static int base=-1; if(base<0) base=lastcross; else if(lastcross!=base){ printf("unusual exit state %c at visit %lld steps %lld\n",'A'+lastcross,v,totalsteps); fflush(stdout); static int cnt=0; if(++cnt>=5) return 0; } }
    if((v & ((1LL<<28)-1))==0){ printf("visit %lld steps %lld minp %d\n",v,totalsteps,minp); fflush(stdout); }
  }
  printf("no cycle within %lld visits; deepest cell %d\n",maxv,minp);
  return 0;
}
