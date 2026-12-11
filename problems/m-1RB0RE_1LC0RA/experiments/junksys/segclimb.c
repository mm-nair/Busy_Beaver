#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N 400000
static unsigned char tape[N];
static int cross[N];
int wr[6][2]={{1,0},{1,0},{0,1},{1,1},{0,0},{1,0}};
int mv[6][2]={{1,1},{-1,1},{-1,-1},{-1,-1},{-1,-1},{-1,0}};
int nx[6][2]={{1,4},{2,0},{3,1},{0,4},{1,5},{3,-1}};
#define MS 40
typedef struct { int x,y,ns; int g[MS],a[MS],b[MS]; } Gen;
int build(Gen*G){
  memset(tape,0,sizeof tape);
  long p=N/2; tape[p]=0;tape[p+1]=1;tape[p+2]=0; long q=p+3;
  for(int i=0;i<G->x;i++){tape[q++]=1;tape[q++]=0;} for(int i=0;i<G->y;i++)tape[q++]=1;
  tape[q++]=0;
  for(int s=0;s<G->ns;s++){
    int g=G->g[s]; if(g==1) tape[q++]=0; else if(g==2){tape[q++]=0;tape[q++]=0;} else if(g==3){tape[q++]=0;tape[q++]=0;tape[q++]=1;tape[q++]=0;}
    for(int i=0;i<G->a[s];i++){tape[q++]=0;tape[q++]=1;} for(int i=0;i<G->b[s];i++) tape[q++]=1;
  }
  return q;
}
int run(Gen*G,int*halt){
  memset(cross,0,sizeof cross); long q=build(G);
  long p=N/2,pos=p,lo=p; int st=0,mc=0; *halt=0;
  for(long long n=0;n<50000000LL;n++){
    int b=tape[pos]; int nst=nx[st][b]; if(nst<0){*halt=1;return 999;}
    tape[pos]=wr[st][b]; long np=pos+mv[st][b]; long e=np>pos?pos:np; cross[e]++; if(cross[e]>mc)mc=cross[e]; pos=np; st=nst;
    if(pos<lo){lo=pos; if(st==0&&tape[pos+1]==1&&tape[pos+2]==0&&n>3) return mc;}
  }
  *halt=2; return 998;
}
int GLUE;
void mutate(Gen*G){
  int r=rand()%6; int s=G->ns?rand()%G->ns:0;
  if(r==0&&G->ns<MS){ int i=G->ns++; G->g[i]=GLUE?rand()%4:0; G->a[i]=1+rand()%8; G->b[i]=rand()%8; }
  else if(r==1&&G->ns>1){ G->ns--; }
  else if(r==2){ G->a[s]+= (rand()%2?1:-1); if(G->a[s]<1)G->a[s]=1; }
  else if(r==3){ G->b[s]+= (rand()%2?1:-1); if(G->b[s]<0)G->b[s]=0; }
  else if(r==4){ if(GLUE) G->g[s]=rand()%4; }
  else { G->y=rand()%3; G->x=1+rand()%20; }
}
int main(int argc,char**argv){
  srand(atoi(argv[1])); int iters=atoi(argv[2]); GLUE=atoi(argv[3]);
  Gen G={5,1,3,{0},{3,3,3},{2,2,2}}; int h; int sc=run(&G,&h);
  for(int it=0;it<iters;it++){
    Gen H=G; int k=1+rand()%3; for(int j=0;j<k;j++) mutate(&H);
    int s2=run(&H,&h); if(h==1){printf("HALT found!\n"); G=H; break;}
    if(h==2) continue;
    if(s2>=sc){ G=H; sc=s2; }
  }
  printf("best cross %d  x=%d y=%d segs:",sc,G.x,G.y); for(int s=0;s<G.ns;s++) printf(" [g%d a%d b%d]",G.g[s],G.a[s],G.b[s]); printf("\n");
}
