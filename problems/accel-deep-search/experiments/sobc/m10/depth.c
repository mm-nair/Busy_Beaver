#include <stdio.h>
#include <stdlib.h>
int main(int argc,char**argv){
  const char*s=argv[1]; long long N=atoll(argv[2]);
  int w[6][2],d[6][2],n[6][2];
  for(int i=0;i<6;i++)for(int b=0;b<2;b++){const char*t=s+7*i+3*b; if(t[2]=='-'){n[i][b]=-1;continue;} w[i][b]=t[0]-'0'; d[i][b]=t[1]=='R'?1:-1; n[i][b]=t[2]-'A';}
  long SZ=1L<<27; unsigned char*tape=calloc(SZ,1); long pos=SZ/2; int st=0; long lo=pos;
  static long long hist[4096]; long cur=pos; int inleft=0; long long visits=0;
  long first=-1;
  for(long long k=0;k<N;k++){
    int b=tape[pos]; if(n[st][b]<0){printf("HALT %lld\n",k);return 0;}
    tape[pos]=w[st][b]; pos+=d[st][b]; st=n[st][b];
    if(pos<lo){lo=pos;}
    if(k==N/4){ first=lo; while(tape[first]==0) first++; }
    if(first>=0){
      long dd=pos-first;
      if(dd<cur) cur=dd;
      if(dd>3000 && cur<3000){ if(cur<0)cur=0; hist[cur]++; visits++; cur=1<<30; }
    }
  }
  printf("visits %lld\n",visits);
  for(int i=0;i<4096;i++) if(hist[i]) printf("depth %d count %lld\n",i,hist[i]);
  return 0;
}
