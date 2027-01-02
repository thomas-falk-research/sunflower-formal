(** Order 72 is impossible without a support restriction. *)
Require Export Finish46 SevenLeft.
From Sunflower Require Import Sunflower IotaRate F23.
Import ListNotations. Local Open Scope nat_scope.

Definition accept46 a b c d p :=
 existsb (fun x=>list_eq_dec49 [a;b;c;d] (fst x) && eq6_49 p (snd x)) ends46.
Definition arrange46 (z:list nat*Counts) :=
 match fst z with
 | [a;b;c;d] => any_order accept46 a b c d (snd z)
 | _ => false end.
Lemma arrange_all46 : forallb arrange46 last7=true.
Proof. vm_compute;reflexivity. Qed.

Definition final_root46 F R :=
 exists a b c d,Frame R a b c d /\ In (root49 F R a b c d) ends46.
Section Fixed.
Variables (F:Family) (R:list nat).
Definition finds_final46 (q:policy) :=
 forall a b c d, Frame R a b c d ->
 q (s F R a) (s F R b) (s F R c) (s F R d) (ps F R a b c d)=true -> final_root46 F R.
Lemma find_final46_left q : finds_final46 q -> finds_final46 (left_swap q).
Proof.
 intros T a b c d H. specialize (T _ _ _ _ (frame_bacd _ _ _ _ _ H)).
 unfold ps in T;rewrite (pair_flip F R b a) in T;exact T.
Qed.
Lemma find_final46_mid q : finds_final46 q -> finds_final46 (mid_swap q).
Proof.
 intros T a b c d H. specialize (T _ _ _ _ (frame_acbd _ _ _ _ _ H)).
 unfold ps in T;rewrite (pair_flip F R c b) in T;exact T.
Qed.
Lemma find_final46_right q : finds_final46 q -> finds_final46 (right_swap q).
Proof.
 intros T a b c d H. specialize (T _ _ _ _ (frame_abdc _ _ _ _ _ H)).
 unfold ps in T;rewrite (pair_flip F R d c) in T;exact T.
Qed.
Lemma find_final46_either q r : finds_final46 q -> finds_final46 r -> finds_final46 (either q r).
Proof.
 intros T S a b c d H;unfold either.
 rewrite orb_true_iff;intros [X|X];[apply (T _ _ _ _ H X)|apply (S _ _ _ _ H X)].
Qed.
Lemma find_final46_orders q : finds_final46 q -> finds_final46 (any_order q).
Proof.
 intro H.
 pose proof (find_final46_either _ _ H (find_final46_right _ H)) as T.
 pose proof (find_final46_either _ _ T (find_final46_either _ _ (find_final46_mid _ T) (find_final46_right _ (find_final46_mid _ T)))) as U.
 pose proof (find_final46_left _ U) as A.
 exact (find_final46_either _ _ U (find_final46_either _ _ A (find_final46_either _ _ (find_final46_mid _ A) (find_final46_right _ (find_final46_mid _ A))))).
Qed.



Lemma find_final46_here : finds_final46 accept46.
Proof.
 intros a b c d H E. exists a,b,c,d. split;[exact H|].
 unfold accept46 in E. apply existsb_exists in E as ([L p]&I&X).
 apply andb_true_iff in X as [T Q]. apply eq6_sound49 in Q.
 cbn [fst snd] in T,Q. unfold list_eq_dec49 in T;destruct (list_eq_dec _ _ _);try discriminate.
 subst L p;exact I.
Qed.
End Fixed.

Theorem exclude72 F : Regular 4 F -> length F=72 -> False.
Proof.
 intros U N. destruct (residual7 _ U N) as (R&a&b&c&d&I&M&H&V).
 pose proof arrange_all46 as P.
 apply forallb_forall with (x:=root49 F R a b c d) in P;[|exact V].
 change (any_order accept46 (s F R a) (s F R b) (s F R c) (s F R d) (ps F R a b c d)=true) in P.
 destruct (find_final46_orders _ _ _ (find_final46_here F R) _ _ _ _ H P)
   as (x&y&z&t&H1&E).
 destruct (move_root49 _ _ _ _ _ _ U I H1) as (F1&Y&K&R1&R2).
 unfold root49 in E. rewrite R1 in E.
 exact (run_final46 _ _ _ _ _ _ K (eq_trans R2 M) E).
Qed.

Theorem g4_71 : GAtMost 4 71.
Proof.
 intros F U D N. destruct (le_dec (length F) 71);auto.
 destruct (take_rows F 72 (conj U (conj D N)) ltac:(lia)) as (Y&L&_).
 exfalso;exact (exclude72 _ Y L).
Qed.

Theorem upper_bound_4_3_72 : UpperBound 4 3 72.
Proof. apply upper_bound_of_sunflower_free_bound;exact g4_71. Qed.
