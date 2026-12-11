#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define W 400000
static unsigned char tape[2*W]; static int cross[2*W];
int wr[6][2]={{1,0},{1,0},{0,1},{1,1},{0,0},{1,0}};
int mv[6][2]={{1,1},{-1,1},{-1,-1},{-1,-1},{-1,-1},{-1,0}};
int nx[6][2]={{1,4},{2,0},{3,1},{0,4},{1,5},{3,-1}};
int has000(unsigned char*w,int len){for(int i=0;i+2<len;i++) if(!w[i]&&!w[i+1]&&!w[i+2]) return 1; return 0;}
int evalw(unsigned char*w,int len,int*halt){
  long long p=W; tape[p++]=0; tape[p++]=1; tape[p++]=0;
  for(int i=0;i<len;i++) tape[p++]=w[i];
  long long hi=p+5,pos=W,lo=W; int st=0; *halt=0; int ret=0;
  for(long long n=0;n<50000000LL;n++){
    int b=tape[pos]; int ns=nx[st][b]; if(ns<0){*halt=1;break;}
    tape[pos]=wr[st][b]; long long np=pos+mv[st][b];
    cross[mv[st][b]>0?pos:np]++;
    pos=np; st=ns; if(pos>hi)hi=pos;
    if(pos<lo){lo=pos; if(st==0&&tape[pos+1]==1&&tape[pos+2]==0&&n>3){ret=1;break;}}
  }
  int mx=0; for(long long q=lo-2;q<hi+3;q++){ if(cross[q]>mx)mx=cross[q]; cross[q]=0;}
  memset(tape+lo-5,0,hi-lo+20);
  if(!ret && !*halt) return 100000;
  return mx;
}
int main(int argc,char**argv){
  srand(atoi(argv[1])); int iters=atoi(argv[2]); int L=atoi(argv[3]);
  static unsigned char best[5000],cur[5000]; int bl=L; for(int i=0;i<bl;i++) best[i]=(i%3==2)?1:rand()%2;
  int h; int bs=evalw(best,bl,&h);
  for(int it=0;it<iters;it++){
    int cl=bl; memcpy(cur,best,cl);
    int nm=1+rand()%4;
    for(int k=0;k<nm;k++){ int op=rand()%3; int i=rand()%(cl+1);
      if(op==0 && cl>0) cur[i%cl]^=1;
      else if(op==1 && cl<4900){ memmove(cur+i+1,cur+i,cl-i); cur[i]=rand()%2; cl++; }
      else if(op==2 && cl>1){ memmove(cur+i%cl,cur+i%cl+1,cl-i%cl-1); cl--; } }
    if(has000(cur,cl)) continue;
    int s=evalw(cur,cl,&h);
    if(h){ printf("HALT found len %d\n",cl); for(int i=0;i<cl;i++)putchar('0'+cur[i]); printf("\n"); return 0;}
    if(s>=bs){ bs=s; bl=cl; memcpy(best,cur,cl); }
  }
  printf("best crossings %d len %d\n",bs,bl); FILE*f=fopen("bestW.txt","w"); for(int i=0;i<bl;i++)fputc('0'+best[i],f); fclose(f);
  for(int i=0;i<bl&&i<200;i++)putchar('0'+best[i]); printf("\n");
}
