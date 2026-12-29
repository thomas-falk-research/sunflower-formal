(** Keep the completed exceptional stars at degree fifteen. Every bit
    position in a retained branch is interpreted in the final dictionary. *)
Require Export Shape.
From Coq Require Import NArith.
Import ListNotations. Local Open Scope nat_scope.
Fixpoint same_masks (u v:list N) :=
 match u,v with
 | [],[]=>true
 | a::t,b::s=>if N.eqb a b then same_masks t s else false
 | _,_=>false
 end.
Lemma equal_masks u v : same_masks u v=true -> u=v.
Proof.
 revert v;induction u as [|a u I];intros [|b v];cbn;try congruence.
 destruct (N.eqb_spec a b);[intros H;rewrite (I _ H);congruence|discriminate].
Qed.
Definition covers15 L (book:list (list N)) :=
 exists E K,NoDup E /\ In K book /\ stored L E K /\
 (forall A,In A L -> In (code E A) K /\ incl A E).
Definition ending15 book : finish := fun K _=>
 (15<=?length (nodup N.eq_dec K)) &&
 (if transitive_bits K then true else existsb (same_masks K) book).
Definition inspect15 book q :=
 quick (3,[0]) (pa q)
 (quick (3,[1]) (pb q)
 (quick (3,[2]) (pc q)
 (quick (3,[]) (15-seen_size q) (ending15 book))))
 (start q) (width q).
Lemma at_end15 book L D : Regular 3 L -> length L=15 ->
 (exists Y B C,In Y L /\ In B (touch Y L) /\ In C (touch Y L) /\ Disjoint B C) ->
 ~covers15 L book -> continues L D (ending15 book).
Proof.
 intros G Len (Y&B&C&I&J&M&S) Bad E K H N W. unfold ending15.
 destruct (Nat.leb_spec 15 (length (nodup N.eq_dec K))) as [T|];[|reflexivity].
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
 assert (Ex:existsb (same_masks K) book=false).
 { apply Bool.not_true_iff_false. rewrite existsb_exists. intros (v&A1&A2).
   apply equal_masks in A2. subst v. apply Bad. exists E,K;auto. }
 rewrite Ex. destruct (transitive_bits K) eqn:TT;[exfalso|reflexivity].
 apply filter_In in J as [J F]. apply filter_In in M as [M R0].
 destruct (Q Y I) as [Y1 Y2]. destruct (Q B J) as [B1 B2]. destruct (Q C M) as [C1 C2].
 apply negb_true_iff in F,R0. unfold transitive_bits in TT. rewrite forallb_forall in TT.
 assert (pair:forall b c, In b K -> In c K ->
     adjacent b c=Bool.eqb (adjacent 7 b) (adjacent 7 c)).
 { intros b c I1 I2. specialize (TT _ I1). rewrite forallb_forall in TT.
   apply Bool.eqb_true_iff,TT,I2. }
 apply (proj2 (sees _ _ _ Y2 B2)) in F. apply (proj2 (sees _ _ _ Y2 C2)) in R0.
 assert (P1:adjacent (code E B) (code E C)=true).
 { rewrite (pair _ _ Y1 B1) in F. rewrite (pair _ _ Y1 C1) in R0.
   rewrite (pair _ _ B1 C1). rewrite Bool.eqb_true_iff in F,R0.
   apply Bool.eqb_true_iff. congruence. }
 rewrite (sees _ _ _ B2 C2),(proj2 (disjointb_correct _ _) S) in P1;discriminate.
Qed.
