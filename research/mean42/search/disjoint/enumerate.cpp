// Literal independent triple enumeration. Complete each vertex star before
// moving to the next point. No ordering assumptions on non-root degrees.
#include <array>
#include <cassert>
#include <iostream>
#include <algorithm>
#include <vector>
#include <cstdint>
using namespace std;
struct Search {
 int d,n,M,lo,peak;
 int deg[16]{},dis[32]{},z=0;
 int row[32]{};
 uint64_t nodes[16]{},solutions=0;
 vector<vector<int>> pool;
 Search(int d,int n,int M,int lo,int peak):d(d),n(n),M(M),lo(lo),peak(peak),pool(n){
   for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)
     pool[i].push_back((1<<i)|(1<<j)|(1<<k));
 }
 bool ok(int a) const {
    for(int t=a;t;t&=t-1)if(deg[__builtin_ctz(t)]>=M)return false;
    int misses=0;
    for(int j=0;j<z;j++){
      int p=a&row[j];
      if(!p && (++misses>peak || dis[j]>=peak))return false;
      for(int i=0;i<j;i++)
        if((a&row[i])==p && (row[j]&row[i])==p)return false;
    }
    return true;
 }
 void add(int a){
   for(int t=a;t;t&=t-1)deg[__builtin_ctz(t)]++;
   row[z]=a;dis[z]=0;
   for(int i=0;i<z;i++)if(!(row[i]&a)){dis[i]++;dis[z]++;}
   z++;
 }
 void undo(){
   int a=row[--z];
   for(int t=a;t;t&=t-1)deg[__builtin_ctz(t)]--;
   for(int i=0;i<z;i++)if(!(row[i]&a))dis[i]--;
 }
 void walk(int x,int start){
   nodes[x]++;
   if(z==d){
      for(int i=0;i<n;i++)if(deg[i]<lo)return;
      solutions++;
      if(solutions==1){cout<<" witness";for(int i=0;i<z;i++)cout<<" "<<row[i];}
      return;
   }
   if(x>=n-2)return;
   int s=0,t=0;
   for(int i=x;i<n;i++){s+=max(0,lo-deg[i]);t+=M-deg[i];}
   if(s>3*(d-z)||t<3*(d-z))return;
   if(deg[x]>=lo)walk(x+1,0);
   if(deg[x]==M)return;
   for(int i=start;i<(int)pool[x].size();i++){
     int a=pool[x][i];if(!ok(a))continue;
     add(a);walk(x,i+1);undo();
   }
 }
};
int main(){
 int d,n,M,lo,peak,r;
 while(cin>>d>>n>>M>>lo>>peak>>r){
   assert(n>=3&&n<=15&&d<32&&r<=d);
   Search w(d,n,M,lo,peak);
   cout<<d<<" "<<n<<" "<<M<<" "<<lo<<" "<<peak<<" "<<r;
   vector<int> seen;
   for(int i=0;i<r;i++){
     int a;cin>>a;
     assert((a&1)&&__builtin_popcount(a)==3&&a<(1<<n)&&w.ok(a));
     assert(find(seen.begin(),seen.end(),a)==seen.end());seen.push_back(a);
     w.add(a);cout<<" "<<a;
   }
   if(r)assert(r==M);
   w.walk(r?1:0,0);
   cout<<" count "<<w.solutions<<" nodes";
   for(int i=0;i<n;i++)cout<<" "<<w.nodes[i];
   cout<<endl;
 }
}
