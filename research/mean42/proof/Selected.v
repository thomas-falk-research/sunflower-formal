Require Import Plans.
Import ListNotations.
Definition plans : list (nat*plan) := [(59,(0,[2]));
(60,(0,[6;6]));
(61,(0,[6;6]));
(62,(0,[4]));
(63,(0,[]));
(64,(0,[]));
(65,(0,[2]));
(66,(0,[4;4]));
(67,(0,[]));
(68,(0,[]));
(69,(0,[]))].
Definition proposed k :=
 snd (hd (0,(0,[])) (filter (fun v=>if list_eq_dec BinNat.N.eq_dec k (nth (fst v) catalogue []) then true else false) plans)).
Definition accepts k :=
 let H:=fam k in match length k with
 | 7 => submitted H 2 (proposed k)
 | 8 => submitted H 0 (proposed k)
 | _ => if 9 <=? length k then forallb (fun a=> price H a 0) H else true end.
Lemma solved : forallb accepts catalogue = true.
Proof. exact (eq_refl true <: forallb accepts catalogue = true). Qed.
Lemma certified k : In k catalogue -> accepts k=true.
Proof. pose proof solved as H. rewrite forallb_forall in H. apply H. Qed.
Print Assumptions certified.
