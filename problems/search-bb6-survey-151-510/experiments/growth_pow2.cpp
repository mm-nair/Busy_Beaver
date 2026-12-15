#include <bits/stdc++.h>
using namespace std;
struct T{int w,d,n;};
T tm_[6][2];
void parse(const string&s){int k=0;for(int q=0;q<6;q++){for(int b=0;b<2;b++){char w=s[k],d=s[k+1],n=s[k+2];k+=3;if(w=='-')tm_[q][b]={0,0,-1};else tm_[q][b]={w-'0',d=='R'?1:-1,n-'A'};}k++;}}
int main(int argc,char**argv){
    int maxk=atoi(argv[1]);
    string m=argv[2];parse(m);
    long cap=1L<<26;
    vector<char> R(cap,0),L(cap,0);
    long pos=0;int st=0;long t=0;long minp=0,maxp=0;
    long next=1;int k=0;
    printf("%s",m.c_str());
    while(k<=maxk){
        char* c=pos>=0?&R[pos]:&L[-pos-1];
        T x=tm_[st][(int)*c];
        if(x.n<0){printf(" HALT@%ld",t);break;}
        *c=x.w;pos+=x.d;st=x.n;t++;
        if(pos>maxp){maxp=pos;if(maxp>=cap-2){printf(" CAP");break;}}
        if(pos<minp){minp=pos;if(-minp>=cap-2){printf(" CAP");break;}}
        if(t==next){if(k>=12)printf(" %d:%ld",k,maxp-minp);k++;next<<=1;}
    }
    printf("\n");
}
