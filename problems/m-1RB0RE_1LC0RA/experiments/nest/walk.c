#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N 4000000
static unsigned char tape[N];
int wr[6][2]={{1,0},{1,0},{0,1},{1,1},{0,0},{1,0}};
int mv[6][2]={{1,1},{-1,1},{-1,-1},{-1,-1},{-1,-1},{-1,0}};
int nx[6][2]={{1,4},{2,0},{3,1},{0,4},{1,5},{3,-1}};
static unsigned char L[N/2]; long Ln;
long hubstep_y2(int x){
  memset(tape,0,N);
  long p=N/4; tape[p]=0;tape[p+1]=1;tape[p+2]=0; long q=p+3;
  for(int i=0;i<x-1;i++){tape[q++]=1;tape[q++]=0;} tape[q++]=1;tape[q++]=1;tape[q++]=0;
  for(long i=0;i<Ln;i++) tape[q++]=L[i];
  long pos=p,lo=p,hi=q; int st=0;
  for(long long n=0;n<500000000LL;n++){
    int b=tape[pos]; int ns=nx[st][b]; if(ns<0) return -1;
    tape[pos]=wr[st][b]; pos+=mv[st][b]; st=ns; if(pos>hi)hi=pos;
    if(pos<lo){lo=pos; if(st==0&&tape[pos+1]==1&&tape[pos+2]==0&&n>3){
      long i=pos+3; while(tape[i]==1&&tape[i+1]==0) i+=2; while(tape[i]==1) i++;
      i++; long r=hi+2; while(r>=i&&tape[r]==0) r--; Ln=0; for(long k=i;k<=r;k++) L[Ln++]=tape[k]; return hi;
    }}
  }
  return -2;
}
void strip(){ long j=0; while(j<Ln&&L[j]==1) j++; if(j>=Ln){Ln=0;return;} memmove(L,L+j+1,Ln-j-1); Ln-=j+1; while(Ln&&L[Ln-1]==0)Ln--; }
int leadS(){ long i=0; int c=0; while(i<Ln){ int m=0; while(i+1<Ln&&L[i]==1&&L[i+1]==0){i+=2;m++;} int j=0; while(i<Ln&&L[i]==1){i++;j++;} i++; if(j==2) c++; else break; } return c; }
int nlev(){ long i=0; int c=0; while(i<Ln){ while(i+1<Ln&&L[i]==1&&L[i+1]==0)i+=2; while(i<Ln&&L[i]==1)i++; i++; c++; } return c; }
int main(int argc,char**argv){
  srand(atoi(argv[1])); long steps=atol(argv[2]); int ps=atoi(argv[3]);
  int maxS=0,maxlev=0; long maxlen=0;
  Ln=0;
  for(long s=0;s<steps;s++){
    if(rand()%100<ps) strip(); else { long r=hubstep_y2(8+rand()%10); if(r<0){printf("HALT/NORET %ld\n",r);return 0;} }
    int a=leadS(), b=nlev(); if(a>maxS){maxS=a; printf("step %ld leadS %d levels %d len %ld\n",s,a,b,Ln);} if(b>maxlev)maxlev=b; if(Ln>maxlen)maxlen=Ln;
    if(Ln>100000){ printf("too long\n"); break; }
  }
  printf("maxS %d maxlev %d maxlen %ld\n",maxS,maxlev,maxlen);
}
