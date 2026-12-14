#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int argc,char**argv){
  const char*s=argv[1]; long long N=atoll(argv[2]); long long from=atoll(argv[3]); int maxv=atoi(argv[4]); int W=atoi(argv[5]); int shift=atoi(argv[6]);
  int w[6][2],d[6][2],n[6][2];
  for(int i=0;i<6;i++)for(int b=0;b<2;b++){const char*t=s+7*i+3*b; if(t[2]=='-'){n[i][b]=-1;continue;} w[i][b]=t[0]-'0'; d[i][b]=t[1]=='R'?1:-1; n[i][b]=t[2]-'A';}
  long SZ=1L<<27; unsigned char*tape=calloc(SZ,1); long pos=SZ/2; int st=0; long lo=pos;
  long first=-1; int nv=0; long cur=1<<30;
  char buf[100000]; int bl=0;
  for(long long k=0;k<N;k++){
    int b=tape[pos]; if(n[st][b]<0){printf("HALT\n");return 0;}
    tape[pos]=w[st][b]; long p0=pos; pos+=d[st][b]; st=n[st][b];
    if(pos<lo)lo=pos;
    if(first<0 && k>=from){ first=lo; while(tape[first]==0) first++; }
    if(first>=0){
      long a0=p0-first-shift, a1=pos-first-shift;
      if(a0>=0 && a1>=0 && a0<W && a1<W && (a0/2)!=(a1/2) && bl<99000){
        bl+=sprintf(buf+bl,"%c%c%ld ", d[0][0]?0:0, 0, 0L);
        bl-=4;
        bl+=sprintf(buf+bl,"%s%c@%ld ", pos<p0?"<":">", 'A'+st, a1/2);
      }
      long dd=pos-first; if(dd<cur)cur=dd;
      if(dd>W+200 && cur<W+200){ nv++; buf[bl]=0; if(nv<=maxv) printf("visit %d: %s\n",nv,buf); bl=0; cur=1<<30; if(nv>=maxv) return 0;}
    }
  }
  return 0;
}
