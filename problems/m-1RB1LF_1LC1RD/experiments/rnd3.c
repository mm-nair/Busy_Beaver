#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2],D[6][2],NS[6][2];
unsigned long long rs=88172645463325252ULL; unsigned rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return (unsigned)rs;}
#define SZ 400000
unsigned char tape[SZ];
int main(int argc,char**argv){
  char*s=argv[1]; int trials=atoi(argv[2]); int maxruns=atoi(argv[3]); int maxval=atoi(argv[4]); long maxsteps=atol(argv[5]); int p00=atoi(argv[6]);
  for(int i=0;i<6;i++)for(int b=0;b<2;b++){char*t=s+i*7+b*3; if(t[2]=='-'){NS[i][b]=-1;continue;} W[i][b]=t[0]-'0'; D[i][b]=t[1]=='R'?1:-1; NS[i][b]=t[2]-'A';}
  long halts=0, oob=0, triple=0;
  for(int tr=0;tr<trials;tr++){
    memset(tape,0,SZ);
    int nr=1+rnd()%maxruns; int runs[64],gaps[64]; int len=0;
    for(int i=0;i<nr;i++){runs[i]=1+rnd()%maxval; gaps[i]=((int)(rnd()%100)<p00)?2:1; len+=runs[i]+gaps[i];}
    int base=SZ/2-len; int p=base;
    for(int i=0;i<nr;i++){ for(int j=0;j<runs[i];j++) tape[p++]=1; if(i<nr-1) p+=gaps[i]; }
    long pos=p+2; int st=2; long n;
    for(n=0;n<maxsteps;n++){
      int b=tape[pos]; int ns=NS[st][b];
      if(ns<0){halts++; if(halts<12){printf("HALT trial %d n %ld:",tr,n); for(int i=0;i<nr;i++)printf(" %d%s",runs[i],(i<nr-1&&gaps[i]==2)?"_":"");printf("\n");} break;}
      tape[pos]=W[st][b]; pos+=D[st][b]; st=ns;
      if(pos<5||pos>SZ-5){oob++;break;}
    }
  }
  printf("trials %d halts %ld oob %ld\n",trials,halts,oob);
}
