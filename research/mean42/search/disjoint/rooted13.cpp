// Search at a maximum-disjointness triple {0,1,2}. Group the other rows
// by their intersection with that triple and sort the singleton group sizes.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
using namespace std;
using Mask = uint64_t;

struct Walk {
    int tag, peak, size, n = 0;
    Mask a[18]{}, target[18]{};
    int dis[18]{};
    uint64_t nodes = 0, solutions = 0;

    bool add(Mask r) {
        int misses = 0;
        for (int i=0; i<n; ++i) {
            if (r==a[i]) return false;
            Mask b = r & a[i];
            if (!b && (++misses>peak || dis[i]==peak)) return false;
            for (int j=0; j<i; ++j)
                if ((r&a[j])==b && (a[i]&a[j])==b) return false;
        }
        for (int i=0; i<n; ++i) dis[i] += !(a[i]&r);
        dis[n] = misses;
        a[n++] = r;
        return true;
    }

    void drop() {
        --n;
        for (int i=0; i<n; ++i) dis[i] -= !(a[i]&a[n]);
    }

    void walk(int k) {
        ++nodes;
        if (n==size) {
            ++solutions;
            cout << tag;
            for (int i=0; i<size; ++i) cout << " " << a[i];
            cout << "\n";
            return;
        }
        // k is the first unused label. At most two fresh ones are needed.
        Mask q = target[n];
        Mask low = q==target[n-1] ? a[n-1] : 0;
        for (int i=3; i<=k; ++i) {
            Mask r = q | (1ULL<<i);
            int l = k + (i==k);
            if (__builtin_popcountll(q)==2) {
                if (r>low && add(r)) {
                    walk(l);
                    drop();
                }
            } else for (int j=i+1; j<=l; ++j) {
                Mask t = r | (1ULL<<j);
                if (t>low && add(t)) {
                    walk(l+(j==l));
                    drop();
                }
            }
        }
    }

    void run() {
        assert(1<=peak && peak<=6 && peak<size && size<=17);
        int k = 3;
        bool good = add(7);
        assert(good);
        for (int i=0; i<peak; ++i) {
            Mask t;
            cin >> t;
            assert(cin && t<512 && __builtin_popcountll(t)==3);
            t <<= 3;
            good = add(t);
            assert(good);
            k = max(k,64-__builtin_clzll(t));
        }
        for (int u=0; u<=3; ++u)
        for (int v=0; v<=u; ++v)
        for (int w=0; w<=v; ++w)
        for (int b=0; b<8; ++b) {
            if (n+u+v+w+__builtin_popcount(b)!=size) continue;
            int j = n;
            for (int i=0; i<3; ++i)
                if ((b>>i)&1) target[j++] = 7^(1<<i);
            for (int i=0; i<u; ++i) target[j++] = 1;
            for (int i=0; i<v; ++i) target[j++] = 2;
            for (int i=0; i<w; ++i) target[j++] = 4;
            assert(j==size);
            walk(k);
        }
    }
};

int main() {
    while (true) {
        Walk w;
        if (!(cin>>w.tag>>w.peak>>w.size)) break;
        w.run();
        cerr << w.tag << ' ' << w.nodes << ' ' << w.solutions << '\n';
    }
}
