// Optional second enumeration for shapes16.py. Numeric mask order within
// each trace. Each singleton cell uses a fixed root bit, the last uses 0.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <tuple>
#include <vector>
using namespace std;
using Mask = uint64_t;
using Offer = pair<Mask,int>;
using Key = pair<Mask,int>;
map<Key, vector<Offer>> memo;
Mask rows[16], trace[16];
long long nodes, leaves, exceptional;

bool add(Mask x, int i) {
    for (int j=0; j<i; j++) {
        if (rows[j]==x) return false;
        for (int h=0; h<j; h++)
            if ((x & (rows[h]|rows[j])) == (rows[h]&rows[j])) return false;
    }
    rows[i] = x;
    return true;
}

// At any step j<n denotes an old label. The only new label offered is n.
void choose(vector<Offer>& seq, int k, Mask y, int lo, int n) {
    if (!k) {
        seq.emplace_back(y,n);
        return;
    }
    for (int j=lo; j<=n; j++)
        choose(seq,k-1,y|(Mask(1)<<j),j+1,max(n,j+1));
}

void visit_link(int i, int n, Mask last) {
    nodes++;
    if (i==16) {
        leaves++;
        for (int j=0; j<16; j++) for (int h=0; h<j; h++)
            if (bool(rows[h]&rows[j]) != (bool(rows[h]&7)==bool(rows[j]&7))) {
                exceptional++;
                cout << "L";
                for (auto x: rows) cout << " " << x;
                cout << "\n";
                return;
            }
        return;
    }
    auto [it,init] = memo.try_emplace(Key(trace[i],n));
    if (init) {
        assert(n>=3 && n+3<=48);
        choose(it->second,trace[i] ? 2 : 3,trace[i],3,n);
    }
    for (auto [x,m]: it->second) if (x>last && add(x,i)) {
        bool same = i<15 && trace[i]==trace[i+1];
        visit_link(i+1,m,same ? x : 0);
    }
}

int main() {
    int z[3], p[3], num=0;
    while (cin >> z[0] >> z[1] >> z[2] >> p[0] >> p[1] >> p[2]) {
        bool valid = add(7,0);
        int n=3, h=1;
        for (int j=0; j<3; j++) {
            assert(0<=z[j] && z[j]<=3 && 0<=p[j] && p[j]<=3);
            if (!z[j]) continue;
            n = max(n,3+z[j]);
            if (valid && !add((7^(1<<j)) | (1<<(2+z[j])),h)) valid=false;
            h++;
        }
        int k=h;
        for (int j=0; j<3; j++)
            for (int a=0; a<p[j]; a++) trace[k++]=1<<j;
        assert(8<=k && k<=13);
        while (k<16) trace[k++]=0;
        nodes=leaves=exceptional=0;
        if (valid) visit_link(h,n,0);
        cout << "R " << num++ << " " << nodes << " " << leaves << " " << exceptional << "\n";
    }
}
