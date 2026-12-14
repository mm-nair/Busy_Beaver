#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define W 400000
static unsigned char tape[2*W]; static int cross[2*W];
int wr[6][2],mvv[6][2],nxx[6][2];
void parse(const char*s){ for(int i=0;i<6;i++)for(int b=0;b<2;b++){const char*t=s+7*i+3*b; if(t[2]=='-'){nxx[i][b]=-1;wr[i][b]=0;mvv[i][b]=0;} else {wr[i][b]=t[0]-'0';mvv[i][b]=t[1]=='R'?1:-1;nxx[i][b]=t[2]-'A';}}}
int Q,DIR,K; unsigned PAT;
int evalw(unsigned char*w,int len,int*halt,int*ret){
  long long p=W; tape[p]=0;
  for(int k=1;k<=K;k++) tape[p-DIR*k]=(PAT>>(K-k))&1;
  for(int i=0;i<len;i++) tape[p-DIR*(K+1+i)]=w[i];
  long long lo=p-(K+len+3),hi=p+(K+len+3),pos=p,edge=p; int st=Q; *halt=0;*ret=0;
  for(long long n=0;n<30000000LL;n++){
    int b=tape[pos]; int ns=nxx[st][b]; if(ns<0){*halt=1;break;}
    tape[pos]=wr[st][b]; long long np=pos+mvv[st][b]; cross[mvv[st][b]>0?pos:np]++;
    pos=np; st=ns; if(pos<lo)lo=pos; if(pos>hi)hi=pos;
    int isrec=(DIR<0)?(pos<edge):(pos>edge);
    if(isrec){edge=pos; if(st==Q){unsigned pat=0; for(int k=1;k<=K;k++) pat=pat*2+tape[pos-DIR*k]; if(pat==PAT){*ret=1;break;}}}
  }
  int mx=0; for(long long q=lo-2;q<hi+3;q++){ if(cross[q]>mx)mx=cross[q]; cross[q]=0; tape[q]=0;}
  return mx;
}
int main(int argc,char**argv){
  parse(argv[1]); Q=argv[2][0]-'A'; DIR=atoi(argv[3]); const char*pat=argv[4]; K=strlen(pat); PAT=0; for(int i=0;i<K;i++) PAT=PAT*2+(pat[i]-'0');
  int iters=atoi(argv[5]); srand(atoi(argv[6]));
  static unsigned char best[6000],cur[6000]; int bl=100; for(int i=0;i<bl;i++) best[i]=rand()%2;
  int h,r; int bs=evalw(best,bl,&h,&r);
  for(int it=0;it<iters;it++){
    int cl=bl; memcpy(cur,best,cl);
    int nm=1+rand()%4;
    for(int k=0;k<nm;k++){ int op=rand()%3; int i=rand()%(cl+1);
      if(op==0 && cl>0) cur[i%cl]^=1;
      else if(op==1 && cl<5000){ memmove(cur+i+1,cur+i,cl-i); cur[i]=rand()%2; cl++; }
      else if(op==2 && cl>1){ memmove(cur+i%cl,cur+i%cl+1,cl-i%cl-1); cl--; } }
    int s=evalw(cur,cl,&h,&r);
    if(h){ printf("%s HALT-from-hub len %d\n",argv[1],cl); return 0;}
    if(!r) s=100000;
    if(s>=bs){ bs=s; bl=cl; memcpy(best,cur,cl); }
  }
  printf("%s %s %s %s maxcross %d len %d\n",argv[1],argv[2],argv[3],argv[4],bs,bl);
}
