#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N 2000000
static unsigned char tape[N];
int wr[6][2]={{1,0},{1,0},{0,1},{1,1},{0,0},{1,0}};
int mv[6][2]={{1,1},{-1,1},{-1,-1},{-1,-1},{-1,-1},{-1,0}};
int nx[6][2]={{1,4},{2,0},{3,1},{0,4},{1,5},{3,-1}};
void rle(long a,long b){
  long i=a; while(i<=b){ int best=0,bp=0,bk=0;
    for(int p=1;p<=2;p++){ if(i+p>b+1)continue; int k=1; while(i+(k+1)*p<=b+1 && !memcmp(tape+i,tape+i+k*p,p)) k++; if(k>=3&&k*p>best){best=k*p;bp=p;bk=k;} }
    if(best){ putchar('('); for(int q=0;q<bp;q++)putchar('0'+tape[i+q]); printf(")^%d ",bk); i+=best; }
    else { putchar('0'+tape[i]); putchar(' '); i++; } }
}
int main(int argc,char**argv){
  char line[100000]; int Y0=atoi(argv[1]);
  while(fgets(line,sizeof line,stdin)){
    int L=strlen(line); while(L&&(line[L-1]=='\n'||line[L-1]=='\r'))line[--L]=0;
    for(int r=0;r<3;r++){
      memset(tape,0,sizeof tape);
      long p=N/2; tape[p]=0;tape[p+1]=1;tape[p+2]=0; long q=p+3;
      for(int i=0;i<6;i++){tape[q++]=1;tape[q++]=0;} for(int i=0;i<Y0+r;i++)tape[q++]=1;
      for(int i=0;i<L;i++) tape[q++]=line[i]-'0';
      long pos=p,lo=p,hi=q; int st=0; long long n=0; int resets=0;
      while(n<2000000000LL){
        int b=tape[pos]; int ns=nx[st][b]; if(ns<0){printf("HALT\n");break;}
        tape[pos]=wr[st][b]; pos+=mv[st][b]; st=ns; n++; if(pos>hi)hi=pos;
        if(pos<lo){lo=pos; if(st==0&&tape[pos+1]==1&&tape[pos+2]==0){
          long i=pos+3; int x=0; while(tape[i]==1&&tape[i+1]==0){i+=2;x++;}
          int y=0; while(tape[i]==1){i++;y++;}
          long rr=hi+2; while(rr>i&&tape[rr]==0) rr--;
          if(y<3){ printf("HUB y=%d xbig=%d J= ",y,x>=8); if(rr>=i) rle(i,rr); else printf("-"); printf("\n"); }
          if(x<=1 && y>20){ resets++; if(resets>=2) break; }
        }}
      }
    }
  }
}
