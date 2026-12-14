#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int argc,char**argv){
  char*s=argv[1]; long N=atol(argv[2]); int rows=atoi(argv[3]); int W=atoi(argv[4]);
  int w[6][2],d[6][2],n[6][2];
  for(int i=0;i<6;i++)for(int b=0;b<2;b++){char*t=s+7*i+3*b; if(t[2]=='-'){n[i][b]=-1;continue;} w[i][b]=t[0]-'0'; d[i][b]=t[1]=='R'?1:-1; n[i][b]=t[2]-'A';}
  int SZ=1<<24; unsigned char*tape=calloc(SZ,1); long pos=SZ/2; int st=0; long lo=pos,hi=pos;
  long every=N/rows; if(every<1)every=1;
  for(long k=0;k<N;k++){
    if(k%every==0){ long c=(lo+hi)/2; char line[1024]; int sc=1; long span=hi-lo+1; if(span>W) sc=(span+W-1)/W;
      int L=0; for(long p=lo;p<=hi && L<W;p+=sc){ int any=0; int hd=0; for(long q=p;q<p+sc&&q<=hi;q++){any|=tape[q]; if(q==pos)hd=1;} line[L++]= hd? 'A'+st : (any?'#':'.'); } line[L]=0;
      printf("%9ld %4d %s\n",k,sc,line); }
    int b=tape[pos]; if(n[st][b]<0){printf("HALT %ld\n",k);return 0;}
    tape[pos]=w[st][b]; pos+=d[st][b]; st=n[st][b]; if(pos<lo)lo=pos; if(pos>hi)hi=pos;
    if(pos<2||pos>SZ-2){printf("tape overflow\n");return 0;}
  }
  printf("span %ld\n",hi-lo+1);
}
