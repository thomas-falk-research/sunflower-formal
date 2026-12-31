"""Translate the canonical exterior triangle tests to Coq bids."""
from emit_quad import Emitter, SCOPE, save, read, family
from itertools import combinations


def code(name, entries):
    e = Emitter(name)
    before = {'11111':'[]','11112':'[[1;1;1;1;1]]','11212':'[[1;1;1;1;1];[1;1;1;1;2]]'}[name]
    text=['Require Export QuadCharts.', SCOPE,
          f'Definition base{name} := Chart {before} {e.n} {family(e.f)} [].',
          f'Lemma ready{name} : ready base{name}.',
          'Proof. split;[reflexivity|split;reflexivity]. Qed.']
    earlier, final = [], []
    for ts,parts,cuts,price in entries:
        g = [t | 1<<i | 1<<j for t,s in zip(ts,parts) for i,j in combinations(s,2)]
        for q,r in cuts:
            v=q | (((1 << (4-q.bit_count()))-1) << max(g).bit_length())
            earlier.append((g+[v],r))
        final.append((g,price))
    db = '[]'
    proof = '(denials_nil _)'
    if earlier:
        key = name+'priors'
        e.make_job(text,earlier,key)
        db = 'early'+name
        text.append(f'Definition {db} := result4 base{name} bids{key}.')
        proof = f'(batch4_sound _ _ _ ready{name} (denials_nil _) passed{key})'
        for i,(g,_) in enumerate(earlier):
            e.images[frozenset(g)]=(i,())
    key = name+'tri'
    e.make_job(text,final,key,db)
    text += [f'Theorem triangles{name} : denials (excluded base{name}) (result4 base{name} bids{key}).',
             f'Proof. exact (batch4_sound _ _ _ ready{name} {proof} passed{key}). Qed.']
    return text


if __name__=='__main__':
    for t, entries in read('triangles').items():
        save('TriPrice'+t,code(t,entries))
