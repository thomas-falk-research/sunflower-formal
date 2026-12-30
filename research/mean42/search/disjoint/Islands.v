(** At peak eight, a six-row part of the disjoint side is isolated
    even when the full link does not split. *)
Require Export Partial.
From Sunflower Require Import IotaRate LowerBound.
Import ListNotations. Local Open Scope nat_scope.

Definition isolated A B:=filter (fun R=>forallb (disjf R) B) A.
Lemma iso_spec A B R : In R (isolated A B) <-> In R A /\ forall S,In S B -> Disjoint R S.
Proof.
 unfold isolated;rewrite filter_In,forallb_forall. split;intros [I J];split;auto;
 intros S V;specialize (J S V);rewrite <-disjf_correct in * || rewrite disjf_correct in *;auto.
Qed.
Definition iso_test K :=
 if length K=?8 then let G:=fam K in
 let H:=isolated G (openTr G) in setnodupb H && (6<=?length H) else true.
Lemma iso_table : forallb iso_test catalogue=true.
Proof. exact (eq_refl true <: forallb iso_test catalogue=true). Qed.
Lemma isolated_six L Y : Regular 3 L -> In Y L -> num Y L=8 ->
 6<=length (isolated (miss Y L) (touch Y L)).
Proof.
 intros U I J. destruct (rep_miss _ _ U I) as (K&g&h&X&Z&C&N&D&E).
 pose proof iso_table as P;rewrite forallb_forall in P;specialize (P _ C).
 unfold iso_test in P;rewrite N,J,Nat.eqb_refl in P.
 rewrite andb_true_iff,Nat.leb_le in P. destruct P as [P Q]. apply setnodupb_correct in P.
 rewrite <- (rmapF_length h). eapply Nat.le_trans;[exact Q|apply SubFamilySetEq_length;[exact P|]].
 destruct U as (U&R&F). destruct (relabel_preserves h g Z 3 3 L U R F) as (U'&R'&_&F').
 intros A H. apply iso_spec in H as [H W]. destruct (E _ H) as (B&V&T).
 rewrite (proj1 (rel_parts h g Z Y L)) in V;apply in_map_iff in V as (S&<-&V).
 exists (rmap h S);split;auto. apply in_map,iso_spec;split;auto.
 intros M M1. apply (proj1 (rel_dis h g Z S M)).
 assert (M2:In (rmap h M) (touch (rmap h Y) (rmapF h L))).
 { rewrite (proj2 (rel_parts h g Z Y L));apply in_map;auto. }
 specialize (W _ (shadow _ _ _ (conj U' (conj R' F')) D E _ M2)).
 intros t J1 J2;apply (proj2 T) in J1. apply (W _ J1),in_tr;split;auto.
 apply in_points;exists A;auto.
Qed.
Lemma separated_support A B : Disjoint (points (isolated A B)) (points B).
Proof.
 intros x I J. apply in_points in I as (R&V&T);apply in_points in J as (S&M&N).
 apply iso_spec in V as [_ W];exact (W S M x T N).
Qed.
Lemma pb_part L A : Regular 3 L -> incl A L -> NoDup A -> Intersecting A -> PB 3 A.
Proof. intros U I D J. destruct (reg_sub _ _ _ U D I) as (X&Y&Z);repeat split;auto. Qed.
Theorem peak_eight F x : Regular 4 F -> Intersecting F -> maximal F x ->
 13<=length (starF x F)<=16 -> mx F x=8 -> length F<35.
Proof.
 intros U J M D E. set (L:=Lx x F).
 assert (W:length L=length (starF x F)) by (unfold L;rewrite Lx_eq,map_length;auto).
 destruct (choose_win L ltac:(intro N;rewrite N in W;simpl in W;lia)) as [Y V].
 assert (K:num Y L=8) by (rewrite <-(peak_eq _ _ V);exact E).
 pose proof (Lx_reg x F U) as P;fold L in P. pose proof (proj1 V) as I.
 set (B:=touch Y L). set (A:=isolated (miss Y L) B).
 assert (O:incl A (miss Y L)) by (intros a H;apply iso_spec in H;tauto).
 assert (S:incl A L) by (intros a H;apply O in H;apply in_DisjointFrom in H;tauto).
 assert (T:incl B L) by (intros a H;apply in_Meeting in H;tauto).
 assert (N:NoDup L) by (apply SetNoDup_NoDup,P).
 assert (NA:NoDup A) by (apply NoDup_filter,NoDup_filter,N).
 apply (partial_blocks F x A B U J M D);auto.
 - apply (pb_part L A P S NA);intros a b H G;apply (apart_inter 2 _ _ P I);auto.
 - apply (pb_part L B P T);[apply NoDup_filter;auto|apply cross_inter;auto;lia].
 - apply separated_support.
 - pose proof (isolated_six _ _ P I K) as R;fold B A in R.
   pose proof (NoDup_incl_length NA O). pose proof (dec_sum Y L) as J1;fold B in J1.
   unfold window. apply andb_true_iff;split;[rewrite andb_true_iff,!Nat.leb_le;unfold num in *;lia|].
   apply orb_true_iff;left;apply Nat.leb_le;lia.
Qed.
