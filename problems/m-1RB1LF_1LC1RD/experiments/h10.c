#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2],D[6][2],NS[6][2];
int main(int argc,char**argv){
  char*s="1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC";
  for(int i=0;i<6;i++)for(int b=0;b<2;b++){char*t=s+i*7+b*3; if(t[2]=='-'){NS[i][b]=-1;continue;} W[i][b]=t[0]-'0'; D[i][b]=t[1]=='R'?1:-1; NS[i][b]=t[2]-'A';}
  int np=argc-6; int P[32]; for(int i=0;i<np;i++) P[i]=atoi(argv[6+i]);
  int m=atoi(argv[1]); int Xmin=atoi(argv[2]), Xmax=atoi(argv[3]), Xstep=atoi(argv[4]); int nmacro=atoi(argv[5]);
  long SZ=1<<24; unsigned char*tape=malloc(SZ);
  long halts=0,oks=0,tos=0;
  for(int X=Xmin;X<=Xmax;X+=Xstep){
    memset(tape,0,SZ); long off=SZ/4, p=off;
    for(int i=0;i<np;i++){ for(int j=0;j<P[i];j++) tape[p++]=1; p++; }
    for(int i=0;i<m;i++){ tape[p++]=1; tape[p++]=1; p++; }
    for(int j=0;j<X;j++) tape[p++]=1;
    long pos=p+2; int st=2; long n; int res=0; int macros=0; long lo=off, hi=pos;
    for(n=0;n<20000000000L;n++){
      int b=tape[pos]; int ns=NS[st][b];
      if(ns<0){res=1;break;}
      tape[pos]=W[st][b]; pos+=D[st][b]; st=ns;
      if(pos<2||pos>SZ-2){res=3;break;}
      if(pos<lo) lo=pos;
      if(pos>hi){ hi=pos; if(st==2 && tape[pos-1]==0 && tape[pos-2]==0 && tape[pos-3]==1){ macros++; if(macros>=nmacro){res=2;break;} } }
    }
    if(res==1){halts++; printf("HALT X=%d n=%ld\n",X,n);} else if(res==2) oks++; else {tos++; printf("TO X=%d res=%d\n",X,res);}
  }
  printf("m=%d P=",m); for(int i=0;i<np;i++) printf("%d,",P[i]); printf(" ok %ld halts %ld to %ld\n",oks,halts,tos);
}
