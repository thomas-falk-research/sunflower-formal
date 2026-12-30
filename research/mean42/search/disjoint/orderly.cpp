#include<algorithm>
#include<cstdint>
#include<cassert>
#include<iostream>
using namespace std;
using U=uint64_t;
int n,dis[14],dst[48],width;U rows[14];__uint128_t proof;
bool add(U a){
 int z=0;
 for(int i=0;i<n;i++){
  auto b=a&rows[i];if(b==0&&(dis[i]==6||++z>6))return false;
  for(int j=0;j<i;j++)if((rows[j]&a)==b&&(rows[j]&rows[i])==b)return false;
 }
 for(int i=0;i<n;i++)dis[i]+=!(a&rows[i]);dis[n]=z;rows[n++]=a;return true;
}
void drop(){--n;for(int i=0;i<n;i++)dis[i]-=!(rows[n]&rows[i]);}
__uint128_t pack(int k){
 __uint128_t z=0;
 for(int i=0;i<width;i++){
   int v=dst[i]?dst[i]-1:k++;
   assert(v<25);z|=__uint128_t(v)<<(5*i);
 }
 assert(z);return z;
}
bool improve(int done,int k,int d){
 if(d==n)return false;
 for(int i=0;i<n;i++)if(!(done>>i&1)){
   int v[3],r=0;U code=0;
   for(U a=rows[i];a;a&=a-1){int j=__builtin_ctzll(a);if(dst[j])code+=1ULL<<(dst[j]-1);else{code+=1ULL<<(k+r);v[r++]=j;}}
   if(code<=rows[d]){
     do{
       for(int h=0;h<r;h++)dst[v[h]]=k+h+1;
       bool ok=code<rows[d];
       if(ok)proof=pack(k+r);
       else ok=improve(done|(1<<i),k+r,d+1);
       for(int h=0;h<r;h++)dst[v[h]]=0;
       if(ok)return true;
     }while(next_permutation(v,v+r));
   }
 }
 return false;
}
void walk(int s,U last){
 if(n==13)return;
 for(int i=0;i<=s;i++)
 for(int j=i+1;j<=max(i+1,s);j++)
 for(int k=j+1;k<=max(j+1,s);k++){
   U r=(1ULL<<i)|(1ULL<<j)|(1ULL<<k);
   if(r<=last||!add(r))continue;
   width=max(s,k+1);
   bool cut=improve(0,0,0);
   cout<<n<<" "<<(cut?U(proof>>60):0)<<" "<<(cut?U(proof&((1ULL<<60)-1)):0);
   if(!cut&&(n==5||n==13))for(int i=0;i<n;i++)cout<<" "<<rows[i];
   cout<<"\n";
   if(!cut)walk(width,r);drop();
 }
}
int main(){walk(0,0);}
