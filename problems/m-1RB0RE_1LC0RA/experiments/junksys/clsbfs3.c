#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N 300000
static unsigned char tape[N];
int wr[6][2]={{1,0},{1,0},{0,1},{1,1},{0,0},{1,0}};
int mv[6][2]={{1,1},{-1,1},{-1,-1},{-1,-1},{-1,-1},{-1,0}};
int nx[6][2]={{1,4},{2,0},{3,1},{0,4},{1,5},{3,-1}};
#define ML 12
typedef struct { int n; unsigned char m[ML], j[ML]; } S;
int mcls(int m){ return m<5?m:5; }
int jcls(int j){ return j==0?0:(j==2?1:(j<6?j-1:5)); }
int MREP[6][5]={{0,0,0,0,0},{1,1,1,1,1},{2,2,2,2,2},{3,3,3,3,3},{4,4,4,4,4},{5,6,7,8,11}};
int JREP[6][5]={{0,0,0,0,0},{2,2,2,2,2},{3,3,3,3,3},{4,4,4,4,4},{5,5,5,5,5},{6,7,8,9,13}};
static unsigned char word[4000]; int wn;
int build(S*s,int r){ wn=0; for(int i=0;i<s->n;i++){ int m=MREP[s->m[i]][r], j=JREP[s->j[i]][r]; for(int k=0;k<m;k++){word[wn++]=1;word[wn++]=0;} for(int k=0;k<j;k++)word[wn++]=1; if(i<s->n-1) word[wn++]=0; } return wn; }
int tolevels(unsigned char*w,int n,S*out){ int i=0,c=0; while(i<n){ int m=0; while(i+1<n&&w[i]==1&&w[i+1]==0){i+=2;m++;} if(i+1==n&&w[i]==1){m++;i++; if(c>=ML) return -1; out->m[c]=mcls(m); out->j[c]=0; c++; break;} int j=0; while(i<n&&w[i]==1){i++;j++;} i++; if(j==1) return -2; if(c>=ML) return -1; out->m[c]=mcls(m); out->j[c]=jcls(j); c++; } out->n=c; return 0; }
int y2(S*in,int r,S*out){
  int n=build(in,r); memset(tape,0,sizeof tape); long p=N/4; tape[p]=0;tape[p+1]=1;tape[p+2]=0; long q=p+3;
  int x=80+r*7; for(int i=0;i<x-1;i++){tape[q++]=1;tape[q++]=0;} tape[q++]=1;tape[q++]=1;tape[q++]=0; for(int i=0;i<n;i++) tape[q++]=word[i];
  long pos=p,lo=p,hi=q; int st=0;
  for(long t=0;t<20000000;t++){ int b=tape[pos]; int ns=nx[st][b]; if(ns<0) return -9; tape[pos]=wr[st][b]; pos+=mv[st][b]; st=ns; if(pos>hi)hi=pos;
    if(pos<lo){lo=pos; if(st==0&&tape[pos+1]==1&&tape[pos+2]==0&&t>3){ long i=pos+3; while(tape[i]==1&&tape[i+1]==0)i+=2; while(tape[i]==1)i++; i++; long rr=hi+2; while(rr>=i&&tape[rr]==0)rr--; static unsigned char w2[4000]; int k=0; for(long z=i;z<=rr;z++) w2[k++]=tape[z]; return tolevels(w2,k,out);} } }
  return -8;
}
int strip(S*in,int r,S*out){ int n=build(in,r); int j=0; while(j<n&&word[j]==1)j++; if(j>=n){out->n=0;return 0;} int k=n-j-1; while(k>0&&word[j+1+k-1]==0)k--; return tolevels(word+j+1,k,out); }
#define HS (1<<22)
S *tab; int cnt=0; unsigned long *keys;
unsigned long key(S*s){ unsigned long h=1469598103934665603UL; h^=s->n; for(int i=0;i<s->n;i++){h=h*1099511628211UL^(s->m[i]*7+s->j[i]+1);} return h?h:1; }
int add(S*s){ unsigned long k=key(s); unsigned long i=k&(HS-1); while(keys[i]){ if(keys[i]==k) return 0; i=(i+1)&(HS-1);} keys[i]=k; tab[cnt++]=*s; return 1; }
int smallrun(S*s){ int best=0,cur=0; for(int i=1;i<s->n;i++){ if(s->j[i]==1 && s->m[i]<5) {cur++; if(cur>best)best=cur;} else cur=0; } return best; }
int main(int argc,char**argv){
  int LIM=atoi(argv[1]); int MAXN=atoi(argv[2]);
  tab=malloc(sizeof(S)*LIM); keys=calloc(HS,sizeof(unsigned long));
  S s0; s0.n=0; add(&s0);
  int head=0, best=0, errs=0, toolong=0;
  while(head<cnt && cnt<LIM-100){
    S cur=tab[head++];
    for(int r=0;r<5;r++){
      S o; int e;
      e=strip(&cur,r,&o); if(e==0){ if(o.n<=MAXN) add(&o); else toolong++; } else if(e!=-1) errs++;
      e=y2(&cur,r,&o); if(e==-9){ printf("HALT!\n"); } if(getenv("DBG")){ printf("from"); for(int i=0;i<cur.n;i++) printf(" (%d,%d)",cur.m[i],cur.j[i]); printf(" r%d e%d ->",r,e); for(int i=0;i<o.n;i++) printf(" (%d,%d)",o.m[i],o.j[i]); printf("\n"); }
      if(e==0){ if(o.n<=MAXN){ if(add(&o)){ int sr=smallrun(&o); if(sr>best){best=sr; printf("small-S run %d:",sr); for(int i=0;i<o.n;i++) printf(" (%d,%d)",o.m[i],o.j[i]); printf("\n"); fflush(stdout);} } } else toolong++; } else if(e!=-1) errs++;
    }
  }
  printf("states %d explored %d toolong %d errs %d bestrun %d\n",cnt,head,toolong,errs,best);
  if(argc>3) for(int z=0;z<cnt;z++){ for(int i=0;i<tab[z].n;i++) printf(" (%d,%d)",tab[z].m[i],tab[z].j[i]); printf("\n"); }
}
