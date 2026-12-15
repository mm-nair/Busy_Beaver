#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2],D[6][2],NS[6][2];
unsigned long long rs=88172645463325252ULL; unsigned rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return (unsigned)rs;}
#define SZ 400000
unsigned char tape[SZ];
long long hist[64];
int main(int argc,char**argv){
  char*s=argv[1]; int trials=atoi(argv[2]); int maxruns=atoi(argv[3]); int maxval=atoi(argv[4]); long maxsteps=atol(argv[5]); int p00=atoi(argv[6]);
  for(int i=0;i<6;i++)for(int b=0;b<2;b++){char*t=s+i*7+b*3; if(t[2]=='-'){NS[i][b]=-1;continue;} W[i][b]=t[0]-'0'; D[i][b]=t[1]=='R'?1:-1; NS[i][b]=t[2]-'A';}
  long halts=0;
  for(int tr=0;tr<trials;tr++){
    memset(tape,0,SZ);
    int nr=1+rnd()%maxruns; int runs[64],gaps[64]; int len=0;
    for(int i=0;i<nr;i++){runs[i]=1+rnd()%maxval; gaps[i]=((int)(rnd()%100)<p00)?2:1; len+=runs[i]+gaps[i];}
    int base=SZ/2-len; int p=base; long lo=base,hi;
    for(int i=0;i<nr;i++){ for(int j=0;j<runs[i];j++) tape[p++]=1; if(i<nr-1) p+=gaps[i]; }
    hi=p; long pos=p+2; int st=2; long n;
    for(n=0;n<maxsteps;n++){
      int b=tape[pos]; int ns=NS[st][b];
      if(ns<0){halts++; break;}
      tape[pos]=W[st][b]; pos+=D[st][b]; st=ns; if(pos<lo)lo=pos; if(pos>hi)hi=pos;
      if((n%37)==0){
        long a=lo; while(a<=hi && !tape[a]) a++; long e=hi; while(e>=a && !tape[e]) e--;
        long z=0,zs=0;
        for(long i=a;i<=e;i++){ if(!tape[i]){ if(z==0) zs=i; z++; } else { if(z>=3){ long d1=labs(zs-pos), d2=labs(zs+z-1-pos); long d=d1<d2?d1:d2; if(zs<=pos && pos<=zs+z-1) d=0; hist[d<63?d:63]++; } z=0; } }
      }
    }
  }
  printf("halts %ld\ninterior 000+ gaps by distance-to-head:",halts);
  for(int d=0;d<64;d++) if(hist[d]) printf(" %d:%lld",d,hist[d]); printf("\n");
}
