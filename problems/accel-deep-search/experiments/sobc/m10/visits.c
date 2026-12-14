#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int argc,char**argv){
  const char*s=argv[1]; long long N=atoll(argv[2]); long long from=atoll(argv[3]); int maxp=atoi(argv[4]); int W=atoi(argv[5]);
  int w[6][2],d[6][2],n[6][2];
  for(int i=0;i<6;i++)for(int b=0;b<2;b++){const char*t=s+7*i+3*b; if(t[2]=='-'){n[i][b]=-1;continue;} w[i][b]=t[0]-'0'; d[i][b]=t[1]=='R'?1:-1; n[i][b]=t[2]-'A';}
  long SZ=1L<<27; unsigned char*tape=calloc(SZ,1); long pos=SZ/2; int st=0; long lo=pos,hi=pos;
  long first=-1; long cur=1<<30; int printed=0; long long nv=0;
  for(long long k=0;k<N;k++){
    int b=tape[pos]; if(n[st][b]<0){printf("HALT %lld\n",k);return 0;}
    tape[pos]=w[st][b]; pos+=d[st][b]; st=n[st][b];
    if(pos<lo)lo=pos; if(pos>hi)hi=pos;
    if(first<0 && k>=from){ first=lo; while(tape[first]==0) first++; }
    if(first>=0){
      long dd=pos-first; if(dd<cur)cur=dd;
      if(dd>W+200 && cur<W+200){
        nv++;
        if(printed<maxp){ printed++;
          printf("%5lld d%4ld ",nv,cur);
          for(long q=first;q<first+W;q++) putchar('0'+tape[q]); printf("\n"); }
        cur=1<<30;
      }
    }
  }
  return 0;
}
