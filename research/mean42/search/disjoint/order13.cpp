#include <cassert>
// Second search. All orders inside each trace, all three root labels distinct.
// No restriction on the multiplicities at the six nontrivial traces.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using Row=uint64_t;
struct Replay {
    int tag, peak, size;
    vector<Row> family;
    uint64_t visited=0;
    bool permitted(Row a) const {
        int missing=0;
        for (auto b:family) {
            if(a==b) return false;
            if(!(a&b)){
                if(++missing>peak) return false;
                int nb=0;
                for(auto t:family) nb+=!(t&b);
                if(nb>=peak) return false;
            }
            for(auto c:family) {
                if(b==c) break;
                if(!((a&b&~c)|((a^b)&c))) return false;
            }
        }
        return true;
    }
    void generate(int trace,int next){
        ++visited;
        if((int)family.size()==size){
            cout<<tag;
            for(auto r:family) cout<<' '<<r;
            cout<<'\n';
            return;
        }
        for(int t=trace;t<=6;t++){
            int arity=(t==1||t==2||t==4)?2:1;
            // Choose a subset of the known non-root labels and fill up
            // with consecutive new labels, even for an empty subset.
            for(int old=0;old<=arity;old++){
                Row r=t;
                for(int j=0;j<arity-old;++j)r|=Row(1)<<(next+j);
                auto extend=[&](Row s){
                    if(!permitted(s))return;
                    family.push_back(s);
                    generate(t,next+arity-old);
                    family.pop_back();
                };
                if(!old)extend(r);
                for(int a=3;old && a<next;++a){
                    if(old==1)extend(r|(Row(1)<<a));
                    else for(int b=3;b<a;++b)extend(r|(Row(1)<<a)|(Row(1)<<b));
                }
            }
        }
    }
};
int main(){
    Replay job;
    while(cin>>job.tag>>job.peak>>job.size){
        assert(1<=job.peak && job.peak<=6 && job.peak<job.size && job.size<=17);
        job.family={7};
        job.visited=0;
        int k=3;
        for(int i=0;i<job.peak;i++){
            Row x;cin>>x;assert(cin && x<512 && __builtin_popcountll(x)==3);job.family.push_back(8*x);
            while((job.family.back()>>k)!=0)++k;
        }
        job.generate(1,k);
        cerr<<job.tag<<' '<<job.visited<<endl;
    }
}
