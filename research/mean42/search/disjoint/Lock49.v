(** The witness cannot be enlarged by a row disjoint from its root. *)
Require Export Twin49 Sharp49.
From Coq Require Import List Arith Lia Bool.
From Sunflower Require Import Sets Sunflower Reflect F23 LinkCombine.
Import ListNotations. Local Open Scope nat_scope.

Fixpoint sub49 (L:list nat) :=
 match L with
 | [] => [[]]
 | x::T => let q:=sub49 T in q++map (cons x) q
 end.
Lemma sub_in49 (p:nat->bool) L : In (filter p L) (sub49 L).
Proof.
 induction L as [|x L IH];[left;auto|]. cbn [filter sub49]. apply in_app_iff.
 destruct (p x);[right;apply in_map,IH|left;auto].
Qed.
Definition design49 n := map (map (Nat.add n)) ten49.
Definition test_solid49 D L :=
 forallb (fun t=>subsetb t L) D &&
 forallb (fun X=>existsb (fun t=>subsetb t X || disjointb t X) D) (sub49 L).
Lemma solid_correct49 D L : test_solid49 D L=true -> solid49 D.
Proof.
 unfold test_solid49;rewrite andb_true_iff,!forallb_forall;intros (A&B) W.
 specialize (B _ (sub_in49 (fun i=>memb i W) L)).
 apply existsb_exists in B as (t&I&H);specialize (A _ I);apply subsetb_correct in A.
 exists t;split;auto. apply orb_true_iff in H as [H|H].
 - left;apply subsetb_correct in H;intros i J;apply H,filter_In in J;apply memb_true_iff,J.
 - right;apply disjointb_correct in H;intros i J K;apply (H i J),filter_In;
   split;[apply A,J|apply memb_true_iff,K].
Qed.
Lemma solid_ten49 : solid49 (design49 8) /\ solid49 (design49 14).
Proof.
 split;[apply (solid_correct49 _ (seq 8 6))|apply (solid_correct49 _ (seq 14 6))];
 vm_compute;reflexivity.
Qed.
Definition split_test49 D E :=
 forallb (fun t=>forallb (fun u=>disjointb (0::t) (1::u)) E) D.
Lemma split_design49 :
 forall t u,In t (design49 8) -> In u (design49 14) -> Disjoint (0::t) (1::u).
Proof.
 assert (V:split_test49 (design49 8) (design49 14)=true) by (vm_compute;reflexivity).
 intros t u I J;unfold split_test49 in V;rewrite forallb_forall in V;specialize (V _ I).
 rewrite forallb_forall in V;apply disjointb_correct,V,J.
Qed.
Lemma repeats49 F a b n :
 incl (copy49 a n) F -> incl (copy49 b n) F -> a<n -> b<n ->
 repeated49 F a b (design49 n).
Proof.
 intros A B X Y t I;apply in_map_iff in I as (u&<-&I).
 split;[intro J;apply in_map_iff in J as (x&J&_);lia|].
 split;[intro J;apply in_map_iff in J as (x&J&_);lia|].
 split;[apply A|apply B];apply in_map_iff;exists u;auto.
Qed.
Theorem locked49 F : incl witness49 F -> ~ContainsKSunflower 3 F ->
 forall W, In W F -> ~Disjoint [0;1;2;3] W.
Proof.
 intros M N W I.
 assert (A:repeated49 F 0 3 (design49 8)) by
  (apply repeats49;try lia;intros t T;apply M;unfold witness49;rewrite !in_app_iff;tauto).
 assert (B:repeated49 F 1 2 (design49 14)) by
  (apply repeats49;try lia;intros t T;apply M;unfold witness49;rewrite !in_app_iff;tauto).
 destruct solid_ten49 as [D E].
 intro O;apply (twin49 F 0 3 1 2 _ _ W N I ltac:(lia) ltac:(lia) A B D E split_design49);intros i X Z;apply (O i);[cbn in X;cbn;tauto|auto].
Qed.

Corollary size_lock49 F : MeetingBound 4 49 -> incl witness49 F ->
 Uniform 4 F -> Distinct F -> ~ContainsKSunflower 3 F -> length F<=49.
Proof.
 intros H P U D N.
 pose proof (H F [0;1;2;3] U D N (P _ (proj1 (proj2 witness_count49)))) as K.
 assert (V:Meeting [0;1;2;3] F=F).
 { unfold Meeting. assert (T:forall W,In W F -> negb (disjointb [0;1;2;3] W)=true).
   intros W I;apply negb_true_iff,Bool.not_true_iff_false.
   rewrite disjointb_correct;apply (locked49 F P N W I).
   clear -T;induction F as [|x L IH];auto. cbn [filter]. rewrite (T x (in_eq _ _)).
   f_equal;apply IH;intros W I;apply T;right;auto. }
 rewrite V in K;exact K.
Qed.
