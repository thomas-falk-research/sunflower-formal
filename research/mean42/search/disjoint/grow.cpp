// Walk by exchanging entire rows. The conflict multiplicity of a candidate
// is the number of selected pairs forming a sunflower with it, plus
// selection, intersection (when requested) and any initial domain bans.
#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
struct Search {
 int n,k,full,fixed; bool stable;
 mt19937 gen;
 vector<int> cnt,pos,free_rows,f,best;
 Search(int n_,int k_,bool inter,int frozen,unsigned seed):
 n(n_),k(k_),full((1<<n)-1),fixed(frozen),stable(inter),gen(seed),
 cnt(1<<n),pos(1<<n,-1) {
   for(int t=0;t<=full;t++) if(__builtin_popcount(t)==k) {
     pos[t]=free_rows.size();free_rows.push_back(t);
   }
 }
 void adjust(int t,int z){
   assert(__builtin_popcount(t)==k);
   int before=cnt[t];cnt[t]+=z;assert(cnt[t]>=0);
   if(!before && cnt[t]){
     int i=pos[t],last=free_rows.back();assert(i>=0);
     free_rows[i]=last;pos[last]=i;free_rows.pop_back();pos[t]=-1;
   } else if(before && !cnt[t]){
     assert(pos[t]<0);pos[t]=free_rows.size();free_rows.push_back(t);
   }
 }
 void subsets(int a,int j,int t,int z){
   if(!j){adjust(t,z);return;}
   while(a){
     int b=a&-a;a-=b;subsets(a,j-1,t+b,z);
   }
 }
 void update(int t,int z){
   adjust(t,z);
   if(stable)subsets(full^t,k,0,z);
   for(int a:f){
     int core=t&a;
     subsets(full^(t|a),k-__builtin_popcount(core),core,z);
   }
 }
 void put(int t){assert(t<=full && !cnt[t]);update(t,1);f.push_back(t);}
 int pop(){
   assert((int)f.size()>fixed);
   int i=fixed+gen()%(f.size()-fixed), t=f[i];
   f[i]=f.back();f.pop_back();update(t,-1);return t;
 }
 void walk(int steps){
   for(int r=0;r<=steps;r++){
     while(!free_rows.empty())put(free_rows[gen()%free_rows.size()]);
     if(f.size()>best.size())best=f;
     if(r==steps || (int)f.size()==fixed)break;
     int num=1+gen()%4;
     if(r%73==0)num=8;
     if(r%127==0)num=12;
     vector<int> ban;
     while(num-- && (int)f.size()>fixed){
       int t=pop();adjust(t,1);ban.push_back(t);
     }
     while(!free_rows.empty())put(free_rows[gen()%free_rows.size()]);
     for(int t:ban)adjust(t,-1);
   }
 }
};
int main(){
 int n,k,inter,fixed,seed,steps,m;
 while(cin>>n>>k>>inter>>fixed>>seed>>steps>>m){
   assert(0<=fixed && fixed<=m && n<=20 && k<=n);
   Search s(n,k,inter,fixed,seed);
   for(int i=0,t;i<m;i++){cin>>t;s.put(t);}
   s.walk(steps);
   for(int t:s.best)cout<<t<<' ';
   cout<<endl;
 }
}
