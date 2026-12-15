#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2],D[6][2],NS[6][2];
int main(int argc,char**argv){
  char*s=argv[1]; long long N=atoll(argv[2]); int maxout=atoi(argv[3]);
  for(int i=0;i<6;i++)for(int b=0;b<2;b++){char*t=s+i*7+b*3; if(t[2]=='-'){NS[i][b]=-1;continue;} W[i][b]=t[0]-'0'; D[i][b]=t[1]=='R'?1:-1; NS[i][b]=t[2]-'A';}
  long SZ=1<<24; unsigned char*tape=calloc(SZ,1); long pos=SZ/2,lo=pos,hi=pos; int st=0; int outs=0;
  long long nextrec=1000;
  for(long long n=0;n<N;n++){
    int b=tape[pos]; int ns=NS[st][b]; if(ns<0){printf("HALT %lld\n",n);return 0;}
    tape[pos]=W[st][b]; pos+=D[st][b]; st=ns;
    int rec=0; if(pos<lo){lo=pos;rec=1;} if(pos>hi){hi=pos;rec=2;}
    if(pos<2||pos>=SZ-2){printf("OOB\n");return 0;}
    if(rec && n>=nextrec && hi-lo<20000){
      nextrec=n+n/50+1;
      printf("%c %c ",rec==1?'L':'R','A'+st);
      for(long i=lo;i<=hi;i++) putchar(i==pos?(tape[i]?'b':'a'):'0'+tape[i]);
      putchar('\n'); if(++outs>=maxout) return 0;
    }
  }
}
