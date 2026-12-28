(** An intersecting 8-block has no triple isolated from all replacements.
    Thus a maximum disjoint neighbourhood of size eight is incompatible
    with a tetrahedron whenever the opposite block has at least five rows. *)
Require Export FacePacking TetraCap.
Import ListNotations. Local Open Scope nat_scope.

Definition twin_test K :=
 if length K =? 8 then let D:=fam K in
 forallb (fun A=>existsb (fun B=>negb (seteqf A B) &&
   existsb (fun x=>memb x B && existsb (fun y=>memb y B && negb (x=?y)) A) A) D) D
 else true.
Lemma twin_table : forallb twin_test catalogue=true.
Proof. vm_compute. reflexivity. Qed.

Lemma twin_miss L Y A : Regular 3 L -> In Y L -> num Y L=8 -> In A (miss Y L) ->
 exists B x y,In B (miss Y L) /\ A<>B /\ In x A /\ In y A /\ In x B /\ In y B /\ x<>y.
Proof.
 intros U I M J. destruct (rep_miss _ _ U I) as (K&g&h&X&Z&C&N&D&E).
 rewrite (proj1 (rel_parts _ _ Z Y L)) in D,E.
 destruct (D _ (in_map (rmap h) _ _ J)) as (A'&A1&A2).
 pose proof twin_table as T. rewrite forallb_forall in T. specialize (T K C).
 unfold twin_test in T. rewrite N,M in T. cbn [Nat.eqb] in T.
 rewrite forallb_forall in T. specialize (T A' A1).
 apply existsb_exists in T as (B'&B1&T). apply andb_true_iff in T as [AB T].
 apply existsb_exists in T as (x&X1&T). apply andb_true_iff in T as [X2 T].
 apply existsb_exists in T as (y&Y1&T). apply andb_true_iff in T as [Y2 Q].
 apply negb_true_iff,Nat.eqb_neq in Q. apply memb_true_iff in X2,Y2.
 destruct (E B' B1) as (B0&B2&B3). apply in_map_iff in B2 as (B&<-&B2).
 assert (R:forall z S, In z (rmap h S) -> In (g z) S).
 { intros z S L1. apply in_map_iff in L1 as (w&<-&L1). rewrite Z;auto. }
 exists B,(g x),(g y). split;auto. split.
 - intro F. subst B. apply negb_true_iff,Bool.not_true_iff_false in AB.
   apply AB,seteqf_correct. eapply SetEq_trans;[apply SetEq_sym,A2|apply SetEq_sym,B3].
 - repeat split;[apply R,(proj2 A2)|apply R,(proj2 A2)|apply R,(proj1 B3)|apply R,(proj1 B3)|];auto.
   intro G. apply (f_equal h) in G. rewrite !X in G;contradiction.
Qed.

Lemma clique_no_tetra L Q f H : Regular 3 L -> tetra L Q f ->
 NoDup H -> incl H L -> Intersecting H -> 4<length H -> incl (map f Q) H -> False.
Proof.
 intros U T P V I N K.
 assert (Z:incl H (map f Q)).
 { intros A J. apply (meets_all_faces _ _ _ _ U T (V A J)).
   intros i W. apply I;auto. apply K,in_map,W. }
 pose proof (NoDup_incl_length P Z). rewrite map_length,(proj1 (proj2 T)) in H0. lia.
Qed.

Theorem eight_no_tetra L Y Q f : Regular 3 L -> 13<=length L ->
 In Y L -> num Y L=8 -> tetra L Q f -> False.
Proof.
 intros U M I E T.
 assert (A:~incl (map f Q) (touch Y L)).
 { intro Incl. eapply (clique_no_tetra _ _ _ _ U T);[| | | |exact Incl].
   - apply NoDup_filter,SetNoDup_NoDup,U.
   - intros S J;apply in_Meeting in J;tauto.
   - apply cross_inter;auto;lia.
   - pose proof (dec_sum Y L);lia. }
 assert (B:~incl (map f Q) (miss Y L)).
 { intro Incl. eapply (clique_no_tetra _ _ _ _ U T);[| | | |exact Incl].
   - apply NoDup_filter,SetNoDup_NoDup,U.
   - intros S J;apply in_DisjointFrom in J;tauto.
   - apply (apart_inter 2 _ _ U I).
   - unfold num in E;lia. }
 assert (W:exists i,In i Q /\ In (f i) (miss Y L)).
 { destruct (existsb (fun i=>disjointb Y (f i)) Q) eqn:V.
   - apply existsb_exists in V as (i&J&V). exists i;split;auto. apply filter_In;split;auto.
     apply (proj2 (proj2 T) i J).
   - exfalso. apply A. intros S J. apply in_map_iff in J as (i&<-&J).
     apply in_Meeting;split;[apply (proj2 (proj2 T) i J)|].
     intro D. apply Bool.not_true_iff_false in V. apply V,existsb_exists.
     exists i;split;auto;apply disjointb_correct,D. }
 destruct W as (i&J&K). destruct (twin_miss _ _ _ U I E K) as (S&x&y&R&F&H&G&X&Z&D).
 apply in_DisjointFrom in R as [R DR]. apply in_DisjointFrom in K as [_ DK].
 pose proof (proj2 (proj2 (proj2 T) i J)) as P. apply P in H,G.
 pose proof (pair_locks _ _ _ _ _ _ U T R (proj1 H) (proj1 G) X Z D) as O.
 apply in_map_iff in O as (j&<-&O).
 apply B. intros V L1. apply in_map_iff in L1 as (r&<-&L1).
 apply in_DisjointFrom;split;[apply (proj2 (proj2 T) r L1)|].
 intros z Y1 Y2. apply (proj2 (proj2 (proj2 T) r L1)) in Y2.
 destruct (Nat.eq_dec z i) as [G1|G1].
 - apply (DR z Y1). apply (proj2 (proj2 T) j O). split;[tauto|]. intro Q1;congruence.
 - apply (DK z Y1),P;tauto.
Qed.
Print Assumptions eight_no_tetra.
