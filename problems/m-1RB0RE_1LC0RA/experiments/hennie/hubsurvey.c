#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define W 300000
static unsigned char tape[2*W]; static int cross[2*W];
int wr[6][2],mvv[6][2],nxx[6][2];
void parse(const char*s){ for(int i=0;i<6;i++)for(int b=0;b<2;b++){const char*t=s+7*i+3*b; if(t[2]=='-'){nxx[i][b]=-1;wr[i][b]=0;mvv[i][b]=0;} else {wr[i][b]=t[0]-'0';mvv[i][b]=t[1]=='R'?1:-1;nxx[i][b]=t[2]-'A';}}}
int dirsign;
int main(int argc,char**argv){
  parse(argv[1]); int K=atoi(argv[2]);
  int bestscore=-1; int bestq=0,bestdir=0; unsigned bestpat=0;
  for(int dir=-1;dir<=1;dir+=2){
    static int cnt[6][1<<6]; memset(cnt,0,sizeof cnt);
    memset(tape,0,sizeof tape);
    long long pos=W,lo=W,hi=W; int st=0;
    for(long long n=0;n<2000000;n++){
      int b=tape[pos]; int ns=nxx[st][b]; if(ns<0)break;
      tape[pos]=wr[st][b]; pos+=mvv[st][b]; st=ns;
      int rec=0; if(pos<lo){lo=pos; rec=-1;} if(pos>hi){hi=pos; rec=1;}
      if(rec==dir){ unsigned pat=0; for(int k=1;k<=K;k++) pat=pat*2+tape[pos-dir*k]; cnt[st][pat]++; }
    }
    for(int q=0;q<6;q++) for(unsigned p=0;p<(1u<<K);p++) if(cnt[q][p]>bestscore){bestscore=cnt[q][p];bestq=q;bestpat=p;bestdir=dir;}
  }
  memset(tape,0,sizeof tape);
  int trials=atoi(argv[3]); int halts=0, noret=0, maxc=0; srand(7);
  for(int t=0;t<trials;t++){
    long long base=W; long long p=base;
    tape[p]=0;
    for(int k=1;k<=K;k++) tape[p-bestdir*k]=(bestpat>>(K-k))&1;
    int len=rand()%200; int dens=rand()%100;
    for(int i=0;i<len;i++) tape[p-bestdir*(K+1+i)]=(rand()%100)<dens;
    long long pos=p,lo=p,hi=p; int st=bestq; int ret=0,halt=0;
    long long ext_lo=p-(K+len+2), ext_hi=p+(K+len+2); if(ext_lo<lo)lo=ext_lo; if(ext_hi>hi)hi=ext_hi;
    long long rec_edge=p;
    for(long long n=0;n<20000000LL;n++){
      int b=tape[pos]; int ns=nxx[st][b]; if(ns<0){halt=1;break;}
      tape[pos]=wr[st][b]; long long np=pos+mvv[st][b]; cross[mvv[st][b]>0?pos:np]++;
      pos=np; st=ns; if(pos<lo)lo=pos; if(pos>hi)hi=pos;
      int isrec = (bestdir<0)? (pos<rec_edge) : (pos>rec_edge);
      if(isrec){ rec_edge=pos; if(st==bestq){ unsigned pat=0; for(int k=1;k<=K;k++) pat=pat*2+tape[pos-bestdir*k]; if(pat==bestpat){ret=1;break;} } }
    }
    int mx=0; for(long long q=lo-2;q<hi+3;q++){ if(cross[q]>mx)mx=cross[q]; cross[q]=0; tape[q]=0;}
    if(halt)halts++; else if(!ret)noret++; else if(mx>maxc)maxc=mx;
  }
  printf("%s hub %c dir %d pat ",argv[1],"ABCDEF"[bestq],bestdir); for(int k=K-1;k>=0;k--)putchar('0'+((bestpat>>k)&1));
  printf(" freq %d halts %d noret %d maxcross %d\n",bestscore,halts,noret,maxc);
}
