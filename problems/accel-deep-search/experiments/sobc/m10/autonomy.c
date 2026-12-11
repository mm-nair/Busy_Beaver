#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2],D[6][2],Nx[6][2];
void parse(const char*s){for(int i=0;i<6;i++)for(int b=0;b<2;b++){const char*t=s+7*i+3*b; if(t[2]=='-'){Nx[i][b]=-1;continue;} W[i][b]=t[0]-'0'; D[i][b]=t[1]=='R'?1:-1; Nx[i][b]=t[2]-'A';}}
typedef struct {unsigned char*t; long pos,lo; int st;} M;
long LEFTW=160;
unsigned long long sig(M*m,long first){unsigned long long h=1469598103934665603ULL; for(long i=0;i<LEFTW;i++){h^=m->t[first+i];h*=1099511628211ULL;} return h;}
int main(int argc,char**argv){
  parse(argv[1]); long long pre=atoll(argv[2]); long cut=atol(argv[3]); int visits=atoi(argv[4]);
  long SZ=1L<<27; M a; a.t=calloc(SZ,1); a.pos=SZ/2; a.st=0; a.lo=a.pos;
  for(long long k=0;k<pre;k++){int b=a.t[a.pos]; if(Nx[a.st][b]<0){printf("HALT\n");return 0;} a.t[a.pos]=W[a.st][b]; a.pos+=D[a.st][b]; a.st=Nx[a.st][b]; if(a.pos<a.lo)a.lo=a.pos;}
  long first=a.lo; while(a.t[first]==0) first++;
  M b; b.t=calloc(SZ,1); memcpy(b.t,a.t,SZ); b.pos=a.pos; b.st=a.st; b.lo=a.lo;
  long ws=first+LEFTW+50, we=ws+2*cut;
  if(b.pos<=we){printf("head inside cut region\n");return 1;}
  memmove(b.t+ws, b.t+we, SZ-we); b.pos-=2*cut;
  int ok=1;
  M* ms[2]={&a,&b};
  unsigned long long seqs[2][2000]; int cnt[2]={0,0};
  for(int r=0;r<2;r++){
    M*m=ms[r]; int inside=0; long long steps=0;
    while(cnt[r]<visits && steps<(1LL<<40)){
      int bb=m->t[m->pos]; if(Nx[m->st][bb]<0){printf("run %d HALT\n",r);break;}
      m->t[m->pos]=W[m->st][bb]; m->pos+=D[m->st][bb]; m->st=Nx[m->st][bb]; steps++;
      int nowin = m->pos < first+LEFTW;
      if(inside && !nowin && m->pos > first+LEFTW+20){ seqs[r][cnt[r]++]=sig(m,first); inside=0; }
      if(nowin) inside=1;
    }
  }
  int same=0; for(int i=0;i<cnt[0]&&i<cnt[1];i++){ if(seqs[0][i]==seqs[1][i]) same++; else {printf("diverge at visit %d\n",i); break;} }
  printf("visits compared %d/%d identical %d\n",cnt[0],cnt[1],same);
  return 0;
}
