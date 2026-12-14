#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int w[6][2],d[6][2],nx[6][2];
int main(int argc,char**argv){
  char*s=argv[1]; long target=atol(argv[2]); int keep=atoi(argv[3]); long N=atol(argv[4]); long rep=atol(argv[5]);
  for(int i=0;i<6;i++)for(int b=0;b<2;b++){char*t=s+7*i+3*b; if(t[2]=='-'){nx[i][b]=-1;continue;} w[i][b]=t[0]-'0'; d[i][b]=t[1]=='R'?1:-1; nx[i][b]=t[2]-'A';}
  long SZ=1L<<27; unsigned char*tape=calloc(SZ,1); long pos=SZ/2; int st=0; long lo=pos,hi=pos; long bounce=0;
  for(long k=0;;k++){
    int b=tape[pos]; tape[pos]=w[st][b]; pos+=d[st][b]; st=nx[st][b];
    if(pos<lo)lo=pos; if(pos>hi){hi=pos; bounce++; if(bounce==target)break;}
  }
  long bestS=-1,bestN=0;
  for(long p=lo;p+6<=hi;){
    long q=p,c=0; while(q+6<=hi+1 && memcmp(tape+q,"\1\1\1\1\1\0",6)==0){q+=6;c++;}
    if(c>bestN){bestN=c;bestS=p;} p=(c?q:p+1);
  }
  long del=(bestN-keep)*6;
  printf("fuel block %ld units at offset %ld; deleting %ld cells; state %c\n",bestN,bestS-lo,del,'A'+st);
  memmove(tape+lo+del,tape+lo,bestS-lo); memset(tape+lo,0,del); lo+=del;
  if(argc>6){ FILE*f=fopen(argv[6],"w"); fprintf(f,"%ld %d\n",pos-lo,st); for(long p=lo;p<=hi;p++) fputc('0'+tape[p],f); fputc('\n',f); fclose(f); return 0; }
  long b2=0;
  for(long k=0;k<N;k++){
    int b=tape[pos]; if(nx[st][b]<0){printf("HALT after %ld more steps, %ld more right-bounces, span %ld\n",k,b2,hi-lo+1);return 0;}
    tape[pos]=w[st][b]; pos+=d[st][b]; st=nx[st][b];
    if(pos<lo)lo=pos; if(pos>hi){hi=pos;b2++; if(rep&&b2%rep==0){printf("%ld B ",b2); for(long p=lo;p<=hi;p++)putchar('0'+tape[p]); printf("\n");}}
    if(pos<2||pos>SZ-3){printf("tape overflow\n");return 0;}
  }
  printf("no halt in %ld more steps (%ld right-bounces), span %ld\n",N,b2,hi-lo+1);
}
