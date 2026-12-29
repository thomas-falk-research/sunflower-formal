(** For any complete 16-triple branch the relation "intersects" is
    tested against equality of the two root bits. A witness to
    non-transitivity must fail this test. *)
Require Export Quick SplitLinks.
From Coq Require Import NArith.
Import ListNotations. Local Open Scope nat_scope.
Definition adjacent a b := negb (N.eqb (N.land a b) 0).
(** On every completed branch mask 7 is present. Compare each
    intersection with equality of the two root-adjacency bits. *)
Definition transitive_bits (K:list N) :=
 forallb (fun b=>forallb (fun c=>
  Bool.eqb (adjacent b c) (Bool.eqb (adjacent 7 b) (adjacent 7 c))) K) K.
Definition complete_cycle : finish := fun K _=>
 (16<=?length (nodup N.eq_dec K)) && transitive_bits K.
Lemma sees E A B : incl A E -> incl B E ->
 adjacent (code E A) (code E B)=true <-> disjointb A B=false.
Proof.
 intros I J. unfold adjacent. rewrite negb_true_iff,N.eqb_neq,disjointb_false_iff.
 split.
 - intro H. destruct (disjointb A B) eqn:M;[|apply disjointb_false_iff;auto].
   exfalso. apply H,N.bits_inj_iff. intro i. rewrite N.land_spec,N.bits_0.
   destruct (_ && _)%bool eqn:G;auto. exfalso. unfold code,indices in G.
   rewrite andb_true_iff,!rowmask_bit,!inb_iff,!in_map_iff in G.
   destruct G as [(x&P&X) (y&Q&Y)].
   assert (x=y) by (rewrite <- (nth_index_of x E (I x X)),<-(nth_index_of y E (J y Y)),P,Q;auto).
   subst y. exact (proj1 (disjointb_correct _ _) M _ X Y).
 - intros (x&X&Y) Z.
   apply (f_equal (fun a=>N.testbit a (N.of_nat (index_of x E)))) in Z.
   cbv beta in Z. rewrite N.land_spec,N.bits_0,(proj2 (code_bit E A x I) X),
     (proj2 (code_bit E B x J) Y) in Z;discriminate.
Qed.

Lemma at_end L D : Regular 3 L -> length L=16 ->
 (exists Y B C,In Y L /\ In B (touch Y L) /\ In C (touch Y L) /\ Disjoint B C) ->
 continues L D complete_cycle.
Proof.
 intros G Len (Y&B&C&I&J&M&S) E K H N W. unfold complete_cycle.
 destruct (Nat.leb_spec 16 (length (nodup N.eq_dec K))) as [T|];[|reflexivity].
 set (covered:=fun A=>forallb (fun x=>memb x E) A).
 assert (cov:forall A,covered A=true <-> incl A E).
 { intro A. unfold covered,incl. rewrite forallb_forall. split;intros P x X;apply memb_true_iff,P,X. }
 set (R:=filter covered L).
 assert (U:incl (nodup N.eq_dec K) (map (code E) R)).
 { intros a Z. apply nodup_In in Z. destruct (W _ Z) as (A&A1&A2&->).
   apply in_map,filter_In;split;auto. apply cov;auto. }
 assert (P:length (nodup N.eq_dec K)<=length R).
 { pose proof (NoDup_incl_length (NoDup_nodup N.eq_dec K) U) as P. rewrite map_length in P;auto. }
 assert (V:incl (map (code E) R) (nodup N.eq_dec K)).
 { apply NoDup_length_incl;auto using NoDup_nodup. rewrite map_length. unfold R.
   eapply Nat.le_trans;[exact (filter_length_le covered L)|rewrite Len;exact T]. }
 assert (A:incl L R).
 { apply NoDup_length_incl;[apply SetNoDup_NoDup,(reg_filter _ _ covered G)|rewrite Len;exact (Nat.le_trans _ _ _ T P)|].
   intros x X. apply filter_In in X;tauto. }
 assert (Q:forall a,In a L -> In (code E a) K /\ incl a E).
 { intros a Z. specialize (A a Z). split.
   - apply (proj1 (nodup_In N.eq_dec K _)),V,in_map;auto.
   - apply filter_In in A. apply cov;tauto. }
 apply filter_In in J as [J F]. apply filter_In in M as [M R0].
 destruct (Q Y I) as [Y1 Y2]. destruct (Q B J) as [B1 B2]. destruct (Q C M) as [C1 C2].
 apply negb_true_iff in F,R0. cbn [andb]. apply Bool.not_true_iff_false.
 unfold transitive_bits. rewrite forallb_forall. intro Z.
 assert (pair:forall b c, In b K -> In c K ->
     adjacent b c=Bool.eqb (adjacent 7 b) (adjacent 7 c)).
 { intros b c I1 I2. specialize (Z _ I1). rewrite forallb_forall in Z.
   apply Bool.eqb_true_iff,Z,I2. }
 apply (proj2 (sees _ _ _ Y2 B2)) in F. apply (proj2 (sees _ _ _ Y2 C2)) in R0.
 assert (P1:adjacent (code E B) (code E C)=true).
 { rewrite (pair _ _ Y1 B1) in F. rewrite (pair _ _ Y1 C1) in R0.
   rewrite (pair _ _ B1 C1). rewrite Bool.eqb_true_iff in F,R0.
   apply Bool.eqb_true_iff. congruence. }
 rewrite (sees _ _ _ B2 C2),(proj2 (disjointb_correct _ _) S) in P1;discriminate.
Qed.
