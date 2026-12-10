#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int argc,char**argv){
  const char*s=argv[1]; long long N=atoll(argv[2]); int maxp=atoi(argv[3]);
  int w[6][2],d[6][2],n[6][2];
  for(int i=0;i<6;i++)for(int b=0;b<2;b++){const char*t=s+7*i+3*b; if(t[2]=='-'){n[i][b]=-1;continue;} w[i][b]=t[0]-'0'; d[i][b]=t[1]=='R'?1:-1; n[i][b]=t[2]-'A';}
  long SZ=1L<<26; unsigned char*tape=calloc(SZ,1); long pos=SZ/2; int st=0; long lo=pos,hi=pos;
  long minvisit=pos; int printed=0; long long lastk=0;
  for(long long k=0;k<N;k++){
    int b=tape[pos]; if(n[st][b]<0){printf("HALT %lld\n",k);return 0;}
    tape[pos]=w[st][b]; pos+=d[st][b]; st=n[st][b];
    if(pos<lo)lo=pos; if(pos>hi)hi=pos;
    if(pos<minvisit) minvisit=pos;
    if(k%1000000==0 && k>0){
      long first=lo; while(first<hi && tape[first]==0) first++;
      long e=first; int ok=0;
      long wl=0; long p=first;
      for(p=first;p+1<hi;p++){ long q=p,c=0; while(q+1<hi&&tape[q]==1&&tape[q+1]==0){q+=2;c++;} if(c>wl){wl=c;e=p;} if(c>0)p=q-1; }
      if(printed<maxp && k-lastk>=atoll(argv[4])){ printed++; lastk=k;
        printf("%lld wall %ld left ",k,wl); for(long q=first;q<e;q++) putchar('0'+tape[q]); printf("\n"); }
    }
  }
  return 0;
}
