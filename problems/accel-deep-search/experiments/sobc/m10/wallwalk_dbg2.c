#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64;
int W[6][2],D[6][2],Nx[6][2];
void parse(const char*s){for(int i=0;i<6;i++)for(int b=0;b<2;b++){const char*t=s+7*i+3*b; if(t[2]=='-'){Nx[i][b]=-1;continue;} W[i][b]=t[0]-'0'; D[i][b]=t[1]=='R'?1:-1; Nx[i][b]=t[2]-'A';}}
#define CAP (1<<22)
unsigned char Lb[CAP]; long Ls, Le;
unsigned char Rb[CAP]; long Rn;
unsigned char word[8]; int WL; u64 n;
int zone, st; long pos; u64 steps; u64 cR,cRc,pR,cL,cLc,pL; int lastfail[2][6];
int chain(int s,int dir,unsigned char*out,u64*cnt){
  unsigned char c[8]; memcpy(c,word,WL); int p=dir==1?0:WL-1,q=s; u64 k=0;
  while(p>=0&&p<WL){int b=c[p]; if(Nx[q][b]<0) return 0; c[p]=W[q][b]; p+=D[q][b]; q=Nx[q][b]; if(++k>1000) return 0;}
  if((p>=WL?1:-1)!=dir||q!=s) return 0; memcpy(out,c,WL); *cnt=k; return 1;
}
int carryR(int s,int d,unsigned char*c,unsigned char*o,u64*cnt){
  unsigned char t[32]; memcpy(t,c,d); memcpy(t+d,word,WL); int P=d+WL,p=d,q=s; u64 k=0;
  while(p>=0&&p<P){int b=t[p]; if(Nx[q][b]<0) return 0; t[p]=W[q][b]; p+=D[q][b]; q=Nx[q][b]; if(++k>1000) return 0;}
  if(p<P||q!=s||memcmp(t+WL,c,d)!=0) return 0; memcpy(o,t,WL); *cnt=k; return 1;
}
int carryL(int s,int d,unsigned char*c,unsigned char*o,u64*cnt){
  unsigned char t[32]; memcpy(t,word,WL); memcpy(t+WL,c,d); int P=d+WL,p=WL-1,q=s; u64 k=0;
  while(p>=0&&p<P){int b=t[p]; if(Nx[q][b]<0) return 0; t[p]=W[q][b]; p+=D[q][b]; q=Nx[q][b]; if(++k>1000) return 0;}
  if(p>=0||q!=s||memcmp(t,c,d)!=0) return 0; memcpy(o,t+d,WL); *cnt=k; return 1;
}
void absorbL(void){ while(Le-Ls>WL+8 && !(zone==0 && pos>=Le-Ls-WL) && memcmp(Lb+Le-WL,word,WL)==0){ Le-=WL; n++; } }
void absorbR(void){ while(Rn>WL+8 && !(zone==2 && pos<WL) && memcmp(Rb,word,WL)==0){ memmove(Rb,Rb+WL,Rn-WL); Rn-=WL; if(zone==2) pos-=WL; n++; } }
int main(int argc,char**argv){
  parse(argv[1]); u64 maxsteps=strtoull(argv[2],0,10); const char*w=argv[3]; WL=strlen(w); for(int i=0;i<WL;i++) word[i]=w[i]-'0';
  u64 report=strtoull(argv[4],0,10);
  Ls=CAP/2; Le=Ls; Lb[Le++]=0; n=0; Rn=0; zone=0; pos=0; st=0; steps=0;
  if(argc>6){
    FILE*f=fopen(argv[6],"r"); static char Lt[CAP],Rt[CAP],wt[16]; unsigned long long nn,ss; int z; long p; int s0;
    if(fscanf(f,"%s %llu %s %s %d %ld %d %llu",Lt,&nn,wt,Rt,&z,&p,&s0,&ss)!=8){printf("bad snapshot\n");return 1;}
    fclose(f);
    Le=Ls; for(char*c=Lt;*c;c++) Lb[Le++]=*c-'0';
    WL=strlen(wt); for(int i=0;i<WL;i++) word[i]=wt[i]-'0';
    n=nn; Rn=0; for(char*c=Rt;*c;c++) Rb[Rn++]=*c-'0';
    zone=z; pos=p; st=s0; steps=ss;
  }
  u64 nextrep=report; u64 it=0;
  while(steps<maxsteps){
    unsigned char *cell;
    if(zone==0){
      if(pos<0){ if(Ls==0){printf("L overflow\n");return 1;} Lb[--Ls]=0; pos=0; }
      cell=&Lb[Ls+pos];
    } else {
      if(pos>=Rn){ Rb[Rn++]=0; if(Rn>=CAP){printf("R overflow\n");return 1;} }
      cell=&Rb[pos];
    }
    int b=*cell;
    if(Nx[st][b]<0){ printf("HALT steps %llu state %c n %llu\n",steps,'A'+st,n); return 0; }
    *cell=W[st][b]; int d=D[st][b]; st=Nx[st][b]; steps++; pos+=d;
    if(zone==0 && pos>=Le-Ls){
      unsigned char o[8]; u64 c;
      int done=0;
      if(n>0 && chain(st,1,o,&c)){ memcpy(word,o,WL); steps+=c*n; zone=2; pos=0; done=1; cR++; }
      for(int d=1; !done && n>0 && d<=8 && d<Le-Ls; d++){
        unsigned char cc[8]; memcpy(cc,Lb+Le-d,d);
        if(carryR(st,d,cc,o,&c)){ cRc++; memcpy(word,o,WL); steps+=c*n; Le-=d; memmove(Rb+d,Rb,Rn); memcpy(Rb,cc,d); Rn+=d; zone=2; pos=d; done=1; }
      }
      if(done){}
      else if(n>0){ pR++; lastfail[0][st]++; if(n>100000){ static int shown=0; if(shown++<3){ printf("bigpeelR steps %llu state %c n %llu word ",steps,'A'+st,n); for(int i=0;i<WL;i++) putchar('0'+word[i]); printf(" Ltail "); for(long i=(Le-Ls>40?Le-40:Ls);i<Le;i++) putchar('0'+Lb[i]); printf("\n"); fflush(stdout); } } memcpy(Lb+Le,word,WL); Le+=WL; n--; }
      else if(Rn>0){ zone=2; pos=0; }
      else { Lb[Le++]=0; if(Le>=CAP){printf("L overflow\n");return 1;} }
    } else if(zone==2 && pos<0){
      unsigned char o[8]; u64 c;
      int done=0;
      if(n>0 && chain(st,-1,o,&c)){ memcpy(word,o,WL); steps+=c*n; zone=0; pos=Le-Ls-1; done=1; cL++; }
      for(int d=1; !done && n>0 && d<=8 && d<Rn; d++){
        unsigned char cc[8]; memcpy(cc,Rb,d);
        if(carryL(st,d,cc,o,&c)){ cLc++; memcpy(word,o,WL); steps+=c*n; memmove(Rb,Rb+d,Rn-d); Rn-=d; memcpy(Lb+Le,cc,d); Le+=d; zone=0; pos=Le-Ls-d-1; done=1; }
      }
      if(done){}
      else if(n>0){ pL++; lastfail[1][st]++; if(n>100000){ static int shownL=0; if(shownL++<3){ printf("bigpeelL steps %llu state %c n %llu word ",steps,'A'+st,n); for(int i=0;i<WL;i++) putchar('0'+word[i]); printf(" Rhead "); for(long i=0;i<Rn&&i<40;i++) putchar('0'+Rb[i]); printf("\n"); fflush(stdout); } } memmove(Rb+WL,Rb,Rn); memcpy(Rb,word,WL); Rn+=WL; pos+=WL; n--; }
      else { zone=0; pos=Le-Ls-1; }
    }
    if((++it & 4095)==0){ absorbL(); absorbR(); }
    if(report && steps>=nextrep){ printf("steps %llu n %llu Llen %ld Rlen %ld\n",steps,n,Le-Ls,Rn); fflush(stdout); while(nextrep<=steps) nextrep+=report; }
  }
  printf("chainR %llu carryR %llu peelR %llu chainL %llu carryL %llu peelL %llu\n",cR,cRc,pR,cL,cLc,pL);
  for(int i=0;i<6;i++) printf("fail state %c R %d L %d\n",'A'+i,lastfail[0][i],lastfail[1][i]);
  printf("no halt within %llu steps, n %llu Llen %ld Rlen %ld\n",steps,n,Le-Ls,Rn);
  if(argc>5 && strcmp(argv[5],"-")!=0){ FILE*g=fopen(argv[5],"w"); for(long i=Ls;i<Le;i++) fputc('0'+Lb[i],g); fprintf(g," %llu ",n); for(int i=0;i<WL;i++) fputc('0'+word[i],g); fputc(' ',g); for(long i=0;i<Rn;i++) fputc('0'+Rb[i],g); fprintf(g," zone %d pos %ld st %d\n",zone,pos,st); fclose(g);}
  return 0;
}
