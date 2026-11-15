//! Bounded falsification of the UNPROVED additive greedy-link budget.
//! Exhaustive at (uniformity, ground)=(3,6) and (4,6); sampled elsewhere.
//! Run: cargo run --release --example chain_budget_search
use std::collections::HashMap;
use sunflower_formal::{plateau::Rng, structure};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Q(u128, u128);
fn gcd(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}
impl Q {
    fn new(a: u128, b: u128) -> Self {
        assert!(b > 0);
        let g = gcd(a, b);
        Self(a / g, b / g)
    }
    fn add(self, b: Self) -> Self {
        Self::new(self.0 * b.1 + b.0 * self.1, self.1 * b.1)
    }
    fn less(self, b: Self) -> bool {
        self.0 * b.1 < b.0 * self.1
    }
    fn text(self) -> String {
        format!("{}/{}", self.0, self.1)
    }
}

fn degrees(f: &[u32]) -> Vec<(u32, usize)> {
    let support = f.iter().fold(0, |a, &b| a | b);
    (0..32)
        .filter(|&p| support & (1 << p) != 0)
        .map(|p| (p, f.iter().filter(|&&a| a & (1 << p) != 0).count()))
        .collect()
}

fn link(f: &[u32], p: u32) -> Vec<u32> {
    let bit = 1 << p;
    f.iter()
        .filter(|&&a| a & bit != 0)
        .map(|&a| a ^ bit)
        .collect()
}

fn free(f: &[u32]) -> bool {
    for i in 0..f.len() {
        for j in 0..i {
            for k in 0..j {
                if structure::is_sunflower(f[i], f[j], f[k]) {
                    return false;
                }
            }
        }
    }
    true
}

fn addable(f: &[u32], x: u32) -> bool {
    for i in 0..f.len() {
        for j in 0..i {
            if structure::is_sunflower(f[i], f[j], x) {
                return false;
            }
        }
    }
    true
}

type BoundsCache = HashMap<Vec<u32>, (Q, Q)>;

fn tie_bounds(f: &[u32], cache: &mut BoundsCache) -> (Q, Q) {
    assert!(!f.is_empty());
    if f == [0] {
        return (Q(0, 1), Q(0, 1));
    }
    let small = f[0].count_ones() <= 2;
    let mut key = f.to_vec();
    key.sort_unstable();
    if small {
        if let Some(&v) = cache.get(&key) {
            return v;
        }
    }
    let ds = degrees(f);
    let max = ds.iter().map(|x| x.1).max().unwrap();
    let cost = Q::new(f.len() as u128, max as u128);
    let mut lo = None;
    let mut hi = Q(0, 1);
    for (point, degree) in ds {
        if degree != max {
            continue;
        }
        let (l, h) = tie_bounds(&link(f, point), cache);
        let l = l.add(cost);
        let h = h.add(cost);
        if lo.map_or(true, |v: Q| l.less(v)) {
            lo = Some(l);
        }
        if hi.less(h) {
            hi = h;
        }
    }
    let answer = (lo.unwrap(), hi);
    if small {
        cache.insert(key, answer);
    }
    answer
}

fn least_chain(f: &[u32]) -> Q {
    let mut f = f.to_vec();
    let mut total = Q(0, 1);
    while f != [0] {
        let ds = degrees(&f);
        let maximum = ds.iter().map(|x| x.1).max().unwrap();
        let point = ds.iter().find(|x| x.1 == maximum).unwrap().0;
        total = total.add(Q::new(f.len() as u128, maximum as u128));
        f = link(&f, point);
    }
    total
}

fn main() {
    // Detector controls independent of the search objective.
    assert!(!free(&[1, 2, 4]));
    assert!(!free(&[3, 5, 9]));
    assert!(free(&[3, 5, 6]));
    let mut cache = HashMap::new();
    for n in [3, 4] {
        let edges: Vec<u32> = (0u32..64).filter(|a| a.count_ones() == n).collect();
        let mut accepted = 0u64;
        let mut worst_best_tie = Q(0, 1);
        let mut worst_worst_tie = Q(0, 1);
        let mut witness = Vec::new();
        let mut tie_sensitive = 0u64;
        let mut tie_witness = Vec::new();
        for bits in 1u64..(1 << edges.len()) {
            let f: Vec<u32> = edges
                .iter()
                .enumerate()
                .filter(|(i, _)| bits & (1 << i) != 0)
                .map(|(_, &a)| a)
                .collect();
            if !free(&f) {
                continue;
            }
            accepted += 1;
            let (lo, hi) = tie_bounds(&f, &mut cache);
            if n == 3 {
                let d = degrees(&f).iter().map(|x| x.1).max().unwrap() as u128;
                let predicted = if d == 1 {
                    Q::new(f.len() as u128 + 2, 1)
                } else {
                    Q::new(f.len() as u128, d).add(Q::new(d, 2)).add(Q(2, 1))
                };
                assert_eq!(lo, predicted);
                assert_eq!(hi, predicted);
            }
            if lo != hi {
                tie_sensitive += 1;
                if tie_witness.is_empty() {
                    tie_witness = f.clone();
                }
            }
            let least = least_chain(&f);
            assert!(!least.less(lo) && !hi.less(least));
            if worst_best_tie.less(lo) {
                worst_best_tie = lo;
            }
            if worst_worst_tie.less(hi) {
                worst_worst_tie = hi;
                witness = f;
            }
        }
        println!("{{\"mode\":\"exhaustive\",\"uniformity\":{n},\"ground\":6,\"families_checked\":{},\"sunflower_free\":{accepted},\"tie_sensitive\":{tie_sensitive},\"first_tie_witness\":{tie_witness:?},\"max_best_tie_sum\":\"{}\",\"max_worst_tie_sum\":\"{}\",\"worst_tie_witness\":{witness:?}}}",
             (1u64 << edges.len()) - 1, worst_best_tie.text(), worst_worst_tie.text());
    }
    let mut rng = Rng::new(20261115);
    for (n, ground) in [(3u32, 8u32), (4, 10), (5, 12)] {
        let mut cands: Vec<u32> = (0..(1u32 << ground))
            .filter(|a| a.count_ones() == n)
            .collect();
        let mut best = Q(0, 1);
        let mut best_f = Vec::new();
        let mut tie_sensitive = 0;
        let mut tie_witness = Vec::new();
        let trials = 500;
        for _ in 0..trials {
            for i in (1..cands.len()).rev() {
                let j = rng.below(i + 1);
                cands.swap(i, j);
            }
            let mut f = Vec::new();
            for &x in &cands {
                if addable(&f, x) {
                    f.push(x);
                }
            }
            assert!(free(&f));
            let (lo, hi) = tie_bounds(&f, &mut cache);
            if lo != hi {
                tie_sensitive += 1;
                if tie_witness.is_empty() {
                    tie_witness = f.clone();
                }
            }
            let sum = least_chain(&f);
            if best.less(sum) {
                best = sum;
                best_f = f;
            }
        }
        // Independently use the repository's existing witness verifier.
        structure::verify_128(&structure::widen(&best_f), n, false).unwrap();
        println!("{{\"mode\":\"random_maximal\",\"uniformity\":{n},\"ground\":{ground},\"seed\":20261115,\"trials\":{trials},\"tie_sensitive\":{tie_sensitive},\"first_tie_witness\":{tie_witness:?},\"max_observed_sum\":\"{}\",\"average\":\"{}\",\"witness\":{best_f:?}}}",
                 best.text(), Q::new(best.0, best.1 * n as u128).text());
    }
}
