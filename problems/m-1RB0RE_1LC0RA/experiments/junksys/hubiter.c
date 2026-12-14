#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N 4000000
static unsigned char tape[N];
int wr[6][2]={{1,0},{1,0},{0,1},{1,1},{0,0},{1,0}};
int mv[6][2]={{1,1},{-1,1},{-1,-1},{-1,-1},{-1,-1},{-1,0}};
int nx[6][2]={{1,4},{2,0},{3,1},{0,4},{1,5},{3,-1}};
void rle(long a,long b){
  long i=a; while(i<=b){ int best=0,bp=0,bk=0;
    for(int p=1;p<=3;p++){ if(i+p>b+1)continue; int k=1; while(i+(k+1)*p<=b+1 && !memcmp(tape+i,tape+i+k*p,p)) k++; if(k>=3&&k*p>best){best=k*p;bp=p;bk=k;} }
    if(best){ putchar('('); for(int q=0;q<bp;q++)putchar('0'+tape[i+q]); printf(")^%d ",bk); i+=best; }
    else { putchar('0'+tape[i]); putchar(' '); i++; } }
}
int main(int argc,char**argv){
  char*W=argv[1]; int hubs=atoi(argv[2]); long long maxsteps=atoll(argv[3]);
  long p=N/2; tape[p]=0;tape[p+1]=1;tape[p+2]=0; long L=strlen(W); for(long i=0;i<L;i++) tape[p+3+i]=W[i]-'0';
  long pos=p, lo=p, hi=p+3+L; int st=0; long long n=0, last=0;
  for(int h=0;h<hubs;h++){
    int got=0;
    for(;n<maxsteps;n++){
      int b=tape[pos]; int ns=nx[st][b]; if(ns<0){printf("HALT at %lld\n",n);return 0;}
      tape[pos]=wr[st][b]; pos+=mv[st][b]; st=ns; if(pos>hi)hi=pos;
      if(pos<lo){lo=pos; if(st==0&&tape[pos+1]==1&&tape[pos+2]==0&&n>last+3){got=1;n++;break;}}
    }
    if(!got){printf("no hub within steps\n");return 0;}
    long r=hi; while(r>pos&&tape[r]==0) r--;
    printf("hub %d steps %lld len %ld : ",h,n-last,r-pos+1); last=n;
    if(r-pos<400) rle(pos+3,r); printf("\n");
  }
}
