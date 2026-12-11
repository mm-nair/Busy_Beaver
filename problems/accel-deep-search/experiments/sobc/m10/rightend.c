#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2],D[6][2],Nx[6][2];
void parse(const char*s){for(int i=0;i<6;i++)for(int b=0;b<2;b++){const char*t=s+7*i+3*b; if(t[2]=='-'){Nx[i][b]=-1;continue;} W[i][b]=t[0]-'0'; D[i][b]=t[1]=='R'?1:-1; Nx[i][b]=t[2]-'A';}}
int main(int argc,char**argv){
  parse(argv[1]); long long pre=atoll(argv[2]); long long N=atoll(argv[3]); int RW=atoi(argv[4]);
  long SZ=1L<<27; unsigned char*t=calloc(SZ,1); long pos=SZ/2; int st=0; long lo=pos,hi=pos;
  long long k;
  for(k=0;k<pre;k++){int b=t[pos]; t[pos]=W[st][b]; pos+=D[st][b]; st=Nx[st][b]; if(pos<lo)lo=pos; if(pos>hi)hi=pos;}
  long first=lo; while(t[first]==0) first++; first-=8; long Q=first+160+60;
  char seen[400][512]; int ns=0; long cnt[400]={0}; long long visits=0;
  for(;k<pre+N;k++){
    int b=t[pos]; if(Nx[st][b]<0){printf("HALT\n");return 0;}
    long p0=pos; t[pos]=W[st][b]; pos+=D[st][b]; st=Nx[st][b]; if(pos>hi)hi=pos;
    if(p0==Q&&pos==Q-1&&st==2){
      visits++;
      char buf[512]; for(int i=0;i<RW;i++) buf[i]='0'+t[hi-RW+1+i]; buf[RW]=0;
      int f=-1; for(int i=0;i<ns;i++) if(!strcmp(seen[i],buf)){f=i;break;}
      if(f<0 && ns<400){strcpy(seen[ns],buf); f=ns++;}
      if(f>=0) cnt[f]++;
    }
  }
  printf("visits %lld distinct right-end windows %d\n",visits,ns);
  for(int i=0;i<ns&&i<12;i++) printf("%ld %s\n",cnt[i],seen[i]);
  return 0;
}
