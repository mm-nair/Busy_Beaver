#include <bits/stdc++.h>
using namespace std;
struct T{int w,d,n;};
T tm_[6][2];
void parse(const string&s){int k=0;for(int q=0;q<6;q++){for(int b=0;b<2;b++){char w=s[k],d=s[k+1],n=s[k+2];k+=3;if(w=='-')tm_[q][b]={0,0,-1};else tm_[q][b]={w-'0',d=='R'?1:-1,n-'A'};}k++;}}
int main(int argc,char**argv){
    string m=argv[1];long N=atol(argv[2]);int evst=argv[3][0]-'A';
    parse(m);
    long cap=1<<22;vector<char> R(cap,0),L(cap,0);
    long pos=0,t=0;int st=0;long maxp=0,minp=0;
    while(t<N){
        char*c=pos>=0?&R[pos]:&L[-pos-1];
        T x=tm_[st][(int)*c];
        if(x.n<0){printf("HALT %ld\n",t);return 0;}
        *c=x.w;pos+=x.d;st=x.n;t++;
        if(pos<minp)minp=pos;
        if(pos>maxp){
            maxp=pos;
            if(st==evst){
                printf("%ld %ld:",t,maxp-minp+1);
                string line;
                long run=0;int cur=-1;
                for(long p=minp;p<maxp;p++){
                    int v=p>=0?R[p]:L[-p-1];
                    if(v==cur)run++;else{if(cur>=0)printf(" %d^%ld",cur,run);cur=v;run=1;}
                }
                if(cur>=0)printf(" %d^%ld",cur,run);
                printf("\n");
            }
        }
    }
}
