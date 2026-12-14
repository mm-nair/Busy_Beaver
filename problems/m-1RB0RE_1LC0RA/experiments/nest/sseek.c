#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N 200000
static unsigned char tape[N];
int wr[6][2]={{1,0},{1,0},{0,1},{1,1},{0,0},{1,0}};
int mv[6][2]={{1,1},{-1,1},{-1,-1},{-1,-1},{-1,-1},{-1,0}};
int nx[6][2]={{1,4},{2,0},{3,1},{0,4},{1,5},{3,-1}};
#define ML 600
typedef struct { short n; unsigned char c[ML]; } W;
int y2(W*in,W*out,int x){
  memset(tape,0,sizeof tape);
  long p=N/4; tape[p]=0;tape[p+1]=1;tape[p+2]=0; long q=p+3;
  for(int i=0;i<x-1;i++){tape[q++]=1;tape[q++]=0;} tape[q++]=1;tape[q++]=1;tape[q++]=0;
  for(int i=0;i<in->n;i++) tape[q++]=in->c[i];
  long pos=p,lo=p,hi=q; int st=0;
  for(long n=0;n<20000000;n++){
    int b=tape[pos]; int ns=nx[st][b]; if(ns<0) return -1;
    tape[pos]=wr[st][b]; pos+=mv[st][b]; st=ns; if(pos>hi)hi=pos;
    if(pos<lo){lo=pos; if(st==0&&tape[pos+1]==1&&tape[pos+2]==0&&n>3){
      long i=pos+3; while(tape[i]==1&&tape[i+1]==0) i+=2; while(tape[i]==1) i++; i++;
      long r=hi+2; while(r>=i&&tape[r]==0) r--; if(r-i+1>ML) return -3; out->n=0; for(long k=i;k<=r;k++) out->c[out->n++]=tape[k]; return 0; }}
  }
  return -2;
}
void strip(W*in,W*out){ int j=0; while(j<in->n&&in->c[j]==1) j++; out->n=0; for(int k=j+1;k<in->n;k++) out->c[out->n++]=in->c[k]; while(out->n&&out->c[out->n-1]==0) out->n--; }
int levels(W*w,int*ms,int*js){ int i=0,c=0; while(i<w->n){ int m=0; while(i+1<w->n&&w->c[i]==1&&w->c[i+1]==0){i+=2;m++;} if(i+1==w->n&&w->c[i]==1){m++;i++; ms[c]=m;js[c]=0;c++;break;} int j=0; while(i<w->n&&w->c[i]==1){i++;j++;} i++; ms[c]=m;js[c]=j;c++; } return c; }
int score(W*w){ int ms[400],js[400]; int c=levels(w,ms,js); int s=0; for(int i=0;i<c;i++) if(js[i]==2) s+= (i==0?1:10); return s*1000 - w->n; }
#define POOL 4000
W pool[POOL]; int pn=0;
unsigned long h(W*w){ unsigned long x=1469598103934665603UL; for(int i=0;i<w->n;i++){x^=w->c[i]+1; x*=1099511628211UL;} return x^w->n; }
#define HS (1<<22)
unsigned long *ht;
int seen(W*w){ unsigned long v=h(w); unsigned long i=v&(HS-1); while(ht[i]){ if(ht[i]==v) return 1; i=(i+1)&(HS-1);} ht[i]=v; return 0; }
int main(int argc,char**argv){
  long iters=atol(argv[1]); srand(atoi(argv[2]));
  ht=calloc(HS,sizeof(unsigned long));
  pool[0].n=0; pn=1; seen(&pool[0]);
  int best=-1000000; long halts=0;
  int statS[64]={0};
  for(long it=0;it<iters;it++){
    int a=rand()%pn, b2=rand()%pn; int pick= score(&pool[a])>score(&pool[b2])?a:b2;
    W out; int r;
    if(rand()%2) { strip(&pool[pick],&out); r=0; } else r=y2(&pool[pick],&out,30+rand()%20);
    if(r==-1){halts++; printf("HALT!\n"); continue;}
    if(r<0) continue;
    if(seen(&out)) continue;
    int ms[400],js[400]; int c=levels(&out,ms,js);
    for(int i=1;i<c;i++) if(js[i]==2 && js[i-1]==2){ int key=ms[i]<63?ms[i]:63; if(!statS[key]){ printf("stacked S level m=%d at pos %d in word len %d levels:",ms[i],i,out.n); for(int t=0;t<c&&t<8;t++) printf(" (%d,%d)",ms[t],js[t]); printf("\n"); fflush(stdout);} statS[key]++; }
    int s=score(&out);
    if(pn<POOL) pool[pn++]=out; else { int k=rand()%POOL; if(score(&pool[k])<s) pool[k]=out; }
  }
  printf("halts %ld\n",halts);
  for(int i=0;i<64;i++) if(statS[i]) printf("m=%d count %d\n",i,statS[i]);
}
