#include <bits/stdc++.h>
using namespace std;
struct T{int w,d,n;};
T tm_[6][2];
static bool parse(const string&s){
    int k=0;
    for(int q=0;q<6;q++){
        for(int b=0;b<2;b++){
            char w=s[k],d=s[k+1],n=s[k+2];k+=3;
            if(w=='-'){tm_[q][b]={0,0,-1};}
            else tm_[q][b]={w-'0',d=='R'?1:-1,n-'A'};
        }
        k++;
    }
    return true;
}
int lz76(const vector<char>&s){
    int n=s.size();if(n==0)return 0;
    int c=1,l=1,i=0,k=1,kmax=1;
    while(true){
        if(s[i+k-1]==s[l+k-1]){k++;if(l+k>n){c++;break;}}
        else{
            if(k>kmax)kmax=k;
            i++;
            if(i==l){c++;l+=kmax;if(l+1>n)break;i=0;k=1;kmax=1;}
            else k=1;
        }
    }
    return c;
}
int main(int argc,char**argv){
    long N=atol(argv[1]);
    string line;
    vector<long> cps={10000,25000,50000,100000,200000};
    while(getline(cin,line)){
        istringstream is(line);int idx;string m;is>>idx>>m;
        parse(m);
        long OFF=N+10;
        vector<char> tape(2*OFF+10,0);
        long pos=OFF;int st=0;long minp=pos,maxp=pos;long t=0;bool halted=false;
        vector<long> ext;vector<long> mins,maxs;
        unordered_set<uint64_t> rcfg,lcfg;long rrec=0,lrec=0;
        unordered_set<uint64_t> rcfg2,lcfg2;long rrec2=0,lrec2=0;
        long ones=0;
        size_t ci=0;
        long dirchg=0;int lastd=0;
        while(t<N){
            char&c=tape[pos];
            T x=tm_[st][(int)c];
            if(x.n<0){halted=true;break;}
            ones+=x.w-c;c=x.w;
            pos+=x.d;st=x.n;t++;
            if(x.d!=lastd){dirchg++;lastd=x.d;}
            if(pos>maxp){
                maxp=pos;
                uint64_t h=st;for(int k=-5;k<=0;k++)h=h*3+tape[pos+k]+0;
                h=h*1315423911ULL+x.d;
                rcfg.insert(h);rrec++;
                if(t>N/2){rcfg2.insert(h);rrec2++;}
            }
            if(pos<minp){
                minp=pos;
                uint64_t h=st;for(int k=0;k<=5;k++)h=h*3+tape[pos+k];
                lcfg.insert(h);lrec++;
                if(t>N/2){lcfg2.insert(h);lrec2++;}
            }
            if(ci<cps.size()&&t==cps[ci]){ext.push_back(maxp-minp);mins.push_back(OFF-minp);maxs.push_back(maxp-OFF);ci++;}
        }
        printf("%d\t%s\t",idx,m.c_str());
        if(halted){printf("HALT\t%ld\n",t);continue;}
        double a1=ext.size()>=4?log((double)ext[3]/ext[1])/log(4.0):-1; // 100k vs 25k
        double a2=ext.size()>=5?log((double)ext[4]/ext[2])/log(4.0):-1; // 200k vs 50k
        double a3=ext.size()>=5?log((double)ext[4]/ext[3])/log(2.0):-1;
        long lo=minp,hi=maxp;
        vector<char> w(tape.begin()+lo,tape.begin()+hi+1);
        int lz=lz76(w);
        double n=w.size();
        double lzn=lz/(n/log2(n));
        set<int> blk6;map<int,int> cnt;
        long tot=0;
        for(size_t i=0;i+6<=w.size();i++){int v=0;for(int k=0;k<6;k++)v=v*2+w[i+k];blk6.insert(v);cnt[v]++;tot++;}
        double H=0;for(auto&p:cnt){double q=(double)p.second/tot;H-=q*log2(q);}
        set<int> blk4;for(size_t i=0;i+4<=w.size();i++){int v=0;for(int k=0;k<4;k++)v=v*2+w[i+k];blk4.insert(v);}
        long runs=1;for(size_t i=1;i<w.size();i++)if(w[i]!=w[i-1])runs++;
        printf("NOHALT\text=%ld\talpha(25-100k)=%.3f\talpha(50-200k)=%.3f\tlz=%.3f\tb4=%zu\tb6=%zu\tH6=%.2f\truns=%ld\tL=%ld R=%ld\trcfg=%zu/%ld\tlcfg=%zu/%ld\trcfg2=%zu/%ld\tlcfg2=%zu/%ld\tdirchg=%ld\tones=%ld\n",
            (long)(maxp-minp),a1,a2,lzn,blk4.size(),blk6.size(),H,runs,OFF-minp,maxp-OFF,rcfg.size(),rrec,lcfg.size(),lrec,rcfg2.size(),rrec2,lcfg2.size(),lrec2,dirchg,ones);
    }
}
