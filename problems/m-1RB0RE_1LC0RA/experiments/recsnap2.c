#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define W 4000000
static unsigned char tape[2*W];
int main(int argc,char**argv){
  char*s=argv[1]; long long S=atoll(argv[2]); int maxsnaps=atoi(argv[3]);
  int wr[6][2],mv[6][2],nx[6][2];
  for(int i=0;i<6;i++)for(int b=0;b<2;b++){char*t=s+7*i+3*b;
    if(t[2]=='-'||t[2]=='H'||t[2]=='Z'){nx[i][b]=-1;wr[i][b]=0;mv[i][b]=0;}
    else{wr[i][b]=t[0]-'0';mv[i][b]=t[1]=='R'?1:-1;nx[i][b]=t[2]-'A';}}
  long long pos=W,lo=W,hi=W; int st=0; long long n;
  long long nrec=0; long long nextsnap=1; int snaps=0;
  for(n=0;n<S;n++){
    int b=tape[pos]; int ns=nx[st][b];
    if(ns<0){printf("HALT %lld\n",n);return 0;}
    tape[pos]=wr[st][b]; pos+=mv[st][b]; st=ns;
    if(pos<1||pos>=2*W-1){printf("OUT %lld\n",n);return 0;}
    int rec=0;
    if(pos<lo){lo=pos;rec=-1;} else if(pos>hi){hi=pos;rec=1;}
    if(rec){nrec++;
      if(nrec>=nextsnap && hi-lo<20000){
        printf("%lld %c %c ",n,rec<0?'L':'R','A'+st);
        for(long long p=lo;p<=hi;p++){ if(p==pos) putchar('A'+st+32); else putchar('0'+tape[p]);}
        putchar('\n'); snaps++; nextsnap=nextsnap+(argc>4?atoll(argv[4]):nextsnap/8+1);
        if(snaps>=maxsnaps) break;}
    }
  }
  printf("END %lld lo %lld hi %lld\n",n,lo-W,hi-W);
}
