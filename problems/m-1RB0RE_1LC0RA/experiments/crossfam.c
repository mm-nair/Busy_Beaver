#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define W 400000
static unsigned char tape[2*W]; static int cross[2*W];
int wr[6][2]={{1,0},{1,0},{0,1},{1,1},{0,0},{1,0}};
int mv[6][2]={{1,1},{-1,1},{-1,-1},{-1,-1},{-1,-1},{-1,0}};
int nx[6][2]={{1,4},{2,0},{3,1},{0,4},{1,5},{3,-1}};
int main(int argc,char**argv){
  const char*pre=argv[1]; const char*mot=argv[2];
  for(int n=1;n<=40;n+=3){
    long long p=W; tape[p++]=0; tape[p++]=1; tape[p++]=0;
    for(const char*c=pre;*c;c++) tape[p++]=*c-'0';
    for(int k=0;k<n;k++) for(const char*c=mot;*c;c++) tape[p++]=*c-'0';
    long long hi=p+5,pos=W,lo=W; int st=0,halt=0,ret=0;
    for(long long s=0;s<100000000LL;s++){
      int b=tape[pos]; int ns=nx[st][b]; if(ns<0){halt=1;break;}
      tape[pos]=wr[st][b]; long long np=pos+mv[st][b]; cross[mv[st][b]>0?pos:np]++;
      pos=np; st=ns; if(pos>hi)hi=pos;
      if(pos<lo){lo=pos; if(st==0&&tape[pos+1]==1&&tape[pos+2]==0&&s>3){ret=1;break;}}
    }
    int mx=0; for(long long q=lo-2;q<hi+3;q++){ if(cross[q]>mx)mx=cross[q]; cross[q]=0;}
    memset(tape+lo-5,0,hi-lo+20);
    printf("n %d crossings %d halt %d ret %d\n",n,mx,halt,ret);
  }
}
