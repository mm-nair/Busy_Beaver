#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int argc,char**argv){
  char*s=argv[1]; FILE*f=fopen(argv[2],"r"); long N=atol(argv[3]); long every=atol(argv[4]); FILE*out=fopen(argv[5],"w");
  int w[6][2],d[6][2],nx[6][2];
  for(int i=0;i<6;i++)for(int b=0;b<2;b++){char*t=s+7*i+3*b; if(t[2]=='-'){nx[i][b]=-1;continue;} w[i][b]=t[0]-'0'; d[i][b]=t[1]=='R'?1:-1; nx[i][b]=t[2]-'A';}
  long head; int st; long long base; if(fscanf(f,"%ld %d %lld\n",&head,&st,&base)<2){return 1;}
  long cap=1L<<26; char*buf=malloc(cap); long len=0; int c;
  while((c=fgetc(f))!=EOF && c!='\n'){ if(len==cap){cap*=2;buf=realloc(buf,cap);} buf[len++]=c-'0'; }
  long M=len*4+(1L<<24); unsigned char*tape=calloc(M,1); long off=M/2-len/2; memcpy(tape+off,buf,len);
  long pos=off+head, lo=off, hi=off+len-1;
  for(long k=0;k<N;k++){
    int b=tape[pos]; if(nx[st][b]<0){ printf("HALT after %ld steps from snapshot (snapshot base %lld), span %ld\n",k,base,hi-lo+1); fprintf(out,"HALT %ld\n",k); fclose(out); return 0; }
    tape[pos]=w[st][b]; pos+=d[st][b]; st=nx[st][b];
    if(pos<lo)lo=pos; if(pos>hi)hi=pos;
    if(pos<1||pos>=M-1){ printf("tape overflow at %ld\n",k); return 0; }
    if(every && k%every==0){ fprintf(out,"%ld %c %ld %ld ",k,'A'+st,pos-lo,hi-lo+1); for(long p=lo;p<=hi;p++) fputc('0'+tape[p],out); fputc('\n',out); fflush(out); }
  }
  printf("no halt in %ld steps, span %ld\n",N,hi-lo+1); fclose(out);
  if(argc>6){ FILE*g=fopen(argv[6],"w"); fprintf(g,"%ld %d 0\n",pos-lo,st); for(long p=lo;p<=hi;p++) fputc('0'+tape[p],g); fputc('\n',g); fclose(g); }
  return 0;
}
