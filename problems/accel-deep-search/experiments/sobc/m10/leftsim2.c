#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2],D[6][2],Nx[6][2];
void parse(const char*s){for(int i=0;i<6;i++)for(int b=0;b<2;b++){const char*t=s+7*i+3*b; if(t[2]=='-'){Nx[i][b]=-1;continue;} W[i][b]=t[0]-'0'; D[i][b]=t[1]=='R'?1:-1; Nx[i][b]=t[2]-'A';}}
#define LW 160
#define PAD 60
unsigned long long sig(unsigned char*t){unsigned long long h=1469598103934665603ULL; for(long i=0;i<LW;i++){h^=t[i];h*=1099511628211ULL;} return h;}
int main(int argc,char**argv){
  parse(argv[1]); long long pre=atoll(argv[2]); int nvis=atoi(argv[3]);
  long SZ=1L<<27; unsigned char*t=calloc(SZ,1); long pos=SZ/2; int st=0; long lo=pos;
  for(long long k=0;k<pre;k++){int b=t[pos]; t[pos]=W[st][b]; pos+=D[st][b]; st=Nx[st][b]; if(pos<lo)lo=pos;}
  long first=lo; while(t[first]==0) first++;
  first-=8;
  long Q=first+LW+PAD;
  unsigned long long raw[20000]; int got=0; unsigned char snap[LW+PAD]; int have=0; int estates[6]={0};
  unsigned char padpat[PAD]; int havepad=0;
  while(got<nvis){
    int b=t[pos]; if(Nx[st][b]<0){printf("HALT raw\n");return 0;}
    long p0=pos; t[pos]=W[st][b]; pos+=D[st][b]; st=Nx[st][b];
    if(p0==Q && pos==Q-1){
      estates[st]++;
      if(st==2){
        if(!havepad){memcpy(padpat,t+first+LW,PAD); havepad=1;}
        else if(memcmp(padpat,t+first+LW,PAD)!=0){ printf("pad differs at entry %d\n",got); }
        if(!have){memcpy(snap,t+first,LW+PAD); have=1;}
        else raw[got++]=sig(t+first);
      }
    }
  }
  printf("entries by state:"); for(int i=0;i<6;i++) printf(" %c=%d",'A'+i,estates[i]); printf("\n");
  unsigned char L[LW+PAD]; memcpy(L,snap,LW+PAD);
  int match=0;
  for(int v=0; v<nvis; v++){
    memcpy(L+LW,padpat,PAD);
    long p=LW+PAD-1; int s=2; long n=0;
    while(p<LW+PAD){ if(p<0){printf("fell left\n");return 1;} int b=L[p]; if(Nx[s][b]<0){printf("HALT left v%d\n",v);return 0;} L[p]=W[s][b]; p+=D[s][b]; s=Nx[s][b]; if(++n>100000000){printf("long\n");return 1;} }
    if(sig(L)==raw[v]) match++; else {printf("mismatch at visit %d\n",v); break;}
  }
  printf("leftsim matched %d of %d\n",match,nvis);
  return 0;
}
