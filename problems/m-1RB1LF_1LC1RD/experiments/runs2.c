#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2],D[6][2],NS[6][2];
long vals[1<<22]; int nv;
void emit(long v){vals[nv++]=v;}
void flush(){ for(int i=0;i<nv;){int j=i; while(j<nv&&vals[j]==vals[i])j++; if(vals[i]==-1)printf(" *"); else if(j-i>1)printf(" %ld^%d",vals[i],j-i); else printf(" %ld",vals[i]); i=j;} nv=0; printf("\n");}
int main(int argc,char**argv){
  char*s=argv[1]; long long N=atoll(argv[2]); int mode=atoi(argv[3]);
  for(int i=0;i<6;i++)for(int b=0;b<2;b++){char*t=s+i*7+b*3; if(t[2]=='-'){NS[i][b]=-1;continue;} W[i][b]=t[0]-'0'; D[i][b]=t[1]=='R'?1:-1; NS[i][b]=t[2]-'A';}
  long SZ=1<<27; unsigned char*tape=calloc(SZ,1); long pos=SZ/2,lo=pos,hi=pos; int st=0;
  for(long long n=0;n<N;n++){
    int b=tape[pos]; int ns=NS[st][b]; if(ns<0){printf("HALT %lld state %c\n",n,'A'+st);return 0;}
    tape[pos]=W[st][b]; pos+=D[st][b]; st=ns;
    int rec=0; if(pos<lo){lo=pos;rec=1;} if(pos>hi){hi=pos;rec=2;}
    if(pos<1||pos>=SZ-1){printf("OOB\n");return 0;}
    if((mode==1&&rec==1)||(mode==2&&rec==2)||(mode==3&&rec)){
      printf("%lld %c %c :",n,rec==1?'L':'R','A'+st);
      long i=lo; long run=0;
      for(i=lo;i<=hi;i++){ if(i==pos)emit(-1); if(tape[i])run++; else {emit(run);run=0;} }
      emit(run); flush();
    }
  }
  printf("RUN pos=%ld width=%ld\n",pos,hi-lo);
}
