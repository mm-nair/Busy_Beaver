#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define W 400000
static unsigned char tape[2*W]; static int cross[2*W];
int wr[6][2]={{1,0},{1,0},{0,1},{1,1},{0,0},{1,0}};
int mv[6][2]={{1,1},{-1,1},{-1,-1},{-1,-1},{-1,-1},{-1,0}};
int nx[6][2]={{1,4},{2,0},{3,1},{0,4},{1,5},{3,-1}};
int main(int argc,char**argv){
  int trials=atoi(argv[1]); srand(atoi(argv[2]));
  int hist[1000]={0}; int worst=0;
  for(int t=0;t<trials;t++){
    long long p=W; tape[p++]=0; tape[p++]=1; tape[p++]=0;
    int mode=rand()%4;
    if(mode==0){ int len=rand()%2000; int dens=rand()%100; for(int i=0;i<len;i++) tape[p++]=(rand()%100)<dens; }
    else { int y=rand()%3; for(int i=0;i<y;i++) tape[p++]=1; int nseg=1+rand()%60;
      for(int s=0;s<nseg;s++){ tape[p++]=0; int a=(mode==1)?1+rand()%4:1+rand()%12; for(int i=0;i<a;i++){tape[p++]=1;tape[p++]=0;} int k=(mode==3)?1+rand()%4:1; for(int i=0;i<k;i++) tape[p++]=1; } }
    long long hi=p+5,pos=W,lo=W; int st=0;
    for(long long n=0;n<300000000LL;n++){
      int b=tape[pos]; int ns=nx[st][b]; if(ns<0)break;
      tape[pos]=wr[st][b]; long long np=pos+mv[st][b];
      long long boundary = mv[st][b]>0 ? pos : np;
      cross[boundary]++;
      pos=np; st=ns; if(pos>hi)hi=pos;
      if(pos<lo){lo=pos; if(st==0&&tape[pos+1]==1&&tape[pos+2]==0&&n>3)break;}
    }
    int mx=0; for(long long q=lo-2;q<hi+3;q++){ if(cross[q]>mx)mx=cross[q]; cross[q]=0;}
    if(mx>999)mx=999; hist[mx]++; if(mx>worst)worst=mx;
    memset(tape+lo-5,0,hi-lo+20);
  }
  printf("max crossings per boundary per bounce, worst %d\n",worst);
  for(int i=0;i<1000;i++) if(hist[i]) printf("%d:%d ",i,hist[i]); printf("\n");
}
