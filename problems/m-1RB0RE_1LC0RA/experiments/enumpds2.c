#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int wr[6][2]={{1,0},{1,0},{0,1},{1,1},{0,0},{1,0}};
int mvR[6][2]={{1,1},{0,1},{0,0},{0,0},{0,0},{0,0}};
int nx[6][2]={{1,4},{2,0},{3,1},{0,4},{1,5},{3,-1}};
int MIRROR=0;
#define MAXN 8
#define MAXS (12*MAXN*4+4)
int n; int d[MAXN][2];
static unsigned char tr[MAXS][3][MAXS];
static int eps[MAXS][MAXS]; static int epsc[MAXS];
static int wl[MAXS*3*MAXS][3]; int wln;
int ctrl(int s,int h,int r){return (s*2+h)*n+r;}
int NC,FIN,MID0;
int mid(int p,int g){return MID0+p*2+g;}
static unsigned char epsflag[MAXS][MAXS];
void add(int p,int g,int q){ if(g<3){ if(tr[p][g][q]) return; tr[p][g][q]=1; } else { if(epsflag[p][q]) return; epsflag[p][q]=1; eps[p][epsc[p]++]=q; } wl[wln][0]=p;wl[wln][1]=g;wl[wln][2]=q;wln++; }
int isRight(int s,int h){ int m=mvR[s][h]; return MIRROR? !m : m; }
int run(){
  NC=12*n; FIN=NC; MID0=NC+1; int S=MID0+NC*2;
  for(int i=0;i<S;i++){ memset(tr[i],0,sizeof(tr[i])); epsc[i]=0; memset(epsflag[i],0,S);}
  wln=0; add(ctrl(0,0,0),2,FIN);
  while(wln){
    wln--; int p=wl[wln][0],g=wl[wln][1],q=wl[wln][2];
    if(g==3){ for(int g2=0;g2<3;g2++) for(int q2=0;q2<S;q2++) if(tr[q][g2][q2]) add(p,g2,q2); continue; }
    for(int p0=0;p0<S;p0++) if(epsflag[p0][p]) add(p0,g,q);
    if(p>=NC) continue;
    int s=p/(2*n), h=(p/n)%2, r=p%n;
    if(nx[s][h]<0) return 1;
    int w=wr[s][h], ns=nx[s][h];
    if(isRight(s,h)){
      for(int r2=0;r2<n;r2++) for(int b=0;b<2;b++) if(d[r2][b]==r){
        int p2=ctrl(ns,b,r2); int m=mid(p2,w); add(p2,w,m); add(m,g,q);
      }
    } else {
      int r2=d[r][w];
      if(g==2) add(ctrl(ns,0,r2),2,q); else add(ctrl(ns,g,r2),3,q);
    }
  }
  return 0;
}

long long cnt=0; int SPLIT=0,NSPLIT=1; long long leafidx=0;
int found=0;
void gen(int pos,int k){
  if(found) return;
  if(pos==2*n){ if(k<n) return; leafidx++; if(leafidx%NSPLIT!=SPLIT) return; cnt++;
    if(!run()){ printf("FOUND n=%d:",n); for(int i=0;i<n;i++)printf(" %d,%d",d[i][0],d[i][1]); printf("\n"); fflush(stdout); found=1; } return; }
  int i=pos/2,a=pos%2;
  if(i>=k) return;
  if(pos==0){ d[0][0]=0; gen(1,k); return; }
  for(int t=0;t<=k && t<n;t++){ d[i][a]=t; gen(pos+1, t==k? k+1:k); if(found) return; }
}
int main(int argc,char**argv){
  n=atoi(argv[1]); MIRROR=atoi(argv[2]); SPLIT=atoi(argv[3]); NSPLIT=atoi(argv[4]);
  if(argc>5){char*m=argv[5]; for(int i=0;i<6;i++)for(int b=0;b<2;b++){char*t=m+7*i+3*b; if(t[2]=='-'){nx[i][b]=-1;wr[i][b]=0;mvR[i][b]=0;} else {wr[i][b]=t[0]-'0'; mvR[i][b]=t[1]=='R'; nx[i][b]=t[2]-'A';}}}
  gen(0,1);
  printf("n=%d split %d/%d checked %lld %s\n",n,SPLIT,NSPLIT,cnt,found?"FOUND":"none"); fflush(stdout);
}
