(** A single replacement at d is forced into ALL three pair cells.
    The completions after deleting d and that replacement cross R. *)
Require Export CrossBudget.
Import ListNotations. Local Open Scope nat_scope.

Lemma disjoint_cells F R a b d : In b R -> b<>a -> b<>d ->
 forall S,In S (cell F R [a;d]) -> ~In S (cell F R [b;d]).
Proof.
 intros B D E S I J. destruct (double _ _ _ _ _ I) as (_&_&_&H).
 destruct (double _ _ _ _ _ J) as (_&X&_). specialize (H b B X);tauto.
Qed.

Lemma cutting_pair F R d q S : Regular 4 F -> d<>q -> ~In q R ->
 In S F -> In d S -> In q S ->
 (exists y, In y R /\ y<>d /\ In y S /\ (forall z,In z R -> In z S -> z=y \/ z=d)) ->
 crossing R (setminus S [d;q]).
Proof.
 intros U D N I X Y (y&A&B&C&E).
 assert (P:In y (setminus S [d;q])).
 { apply in_setminus_iff. cbn;intuition congruence. }
 assert (M:length (setminus S [d;q])=2).
 { rewrite length_setminus.
   - rewrite (proj1 (member_size _ _ U _ I));auto.
   - apply (member_size _ _ U _ I).
   - repeat constructor;cbn;intuition congruence.
   - intros v [<-|[<-|[]]];auto. }
 assert (K:NoDup (setminus S [d;q])) by (apply NoDup_filter,(member_size _ _ U _ I)).
 assert (Z:forall z,In z (setminus S [d;q]) -> z<>y -> ~In z R).
 { intros z H J V. apply in_setminus_iff in H as [W L].
   specialize (E z V W). cbn in L;intuition congruence. }
 destruct (setminus S [d;q]) as [|a [|b [|c T]]];try discriminate.
 inversion K as [|? ? H ?]. cbn in H. destruct P as [<-|[<-|[]]].
 - exists a,b. split;auto. split;[apply Z;cbn;intuition congruence|].
   intro z;cbn;intuition congruence.
 - exists b,a. split;auto. split;[apply Z;cbn;intuition congruence|].
   intro z;cbn;intuition congruence.
Qed.

Theorem shared_cut F R a b c d : Regular 4 F -> In R F -> Frame R a b c d ->
 splitb F a=true -> splitb F b=true -> splitb F c=true ->
 ne0 (pigment F R d)=true ->
 pair F R a d+pair F R b d+pair F R c d<=4.
Proof.
 intros U I H E G J T. frame_split H.
 assert (A:In a R) by (apply inside;auto). assert (B:In b R) by (apply inside;auto).
 assert (C:In c R) by (apply inside;auto). assert (D:In d R) by (apply inside;auto).
 destruct (alive _ _ _ U I D T) as (q&Q&_).
 pose proof (proj1 (tone_row _ _ _ _ U I D Q)) as N.
 assert (V:d<>q) by congruence.
 set (M:=cell F R [a;d]++cell F R [b;d]++cell F R [c;d]).
 assert (W:NoDup M).
 { unfold M. apply NoDup_app_disjoint.
   - apply NoDup_filter,SetNoDup_NoDup,U.
   - apply NoDup_app_disjoint;try apply NoDup_filter,SetNoDup_NoDup,U.
     apply disjoint_cells;auto;congruence.
   - intros S X Y. apply in_app_iff in Y as [Y|Y].
     + exact (disjoint_cells F R a b d B ltac:(congruence) ltac:(congruence) S X Y).
     + exact (disjoint_cells F R a c d C ltac:(congruence) ltac:(congruence) S X Y). }
 assert (L:forall S, In S M -> In S F /\ Subset [d;q] S /\ crossing R (setminus S [d;q])).
 { intros S X.
   assert (K:forall u v w, Frame R u v w d -> In u R -> u<>d -> splitb F u=true ->
     In S (cell F R [u;d]) -> In S F /\ Subset [d;q] S /\ crossing R (setminus S [d;q])).
   { intros u v w P R1 Y O Z. destruct (double _ _ _ _ _ Z) as (L1&L2&L3&L4).
     pose proof (edge_force _ _ _ _ _ _ _ U I (frame_adbc _ _ _ _ _ P)
       (valid_split _ _ _ I R1 O) Q _ Z) as L5.
     split;auto. split;[intros z [<-|[<-|[]]];auto|].
     apply (cutting_pair _ _ _ _ _ U V N L1 L3 L5). exists u;auto. }
   unfold M in X. rewrite !in_app_iff in X. destruct X as [X|[X|X]].
   - apply (K _ _ _ H);auto.
   - apply (K _ _ _ (frame_bacd _ _ _ _ _ H));auto.
   - apply (K _ _ _ (frame_cabd _ _ _ _ _ H));auto. }
 assert (S:Regular 4 M).
 { apply (reg_sub _ _ _ U W). intros Z P. apply (L Z P). }
 assert (P:Regular 2 (link [d;q] M)).
 { apply (reg_link 4 M [d;q] S). repeat constructor;cbn;intuition congruence. }
 assert (K:forall Z, In Z (link [d;q] M) -> crossing R Z).
 { intros Z O. apply in_link_inv in O as (Y&Y1&_&->). apply (L Y Y1). }
 pose proof (bipartite_four _ _ P (proj2 (member_size _ _ U _ I)) K) as Cap.
 unfold link in Cap. rewrite map_length in Cap.
 assert (Z:filter (containsb [d;q]) M=M).
 { assert (Keep:forall T, incl T M -> filter (containsb [d;q]) T=T).
   { intro T0. induction T0 as [|Y T1 IH];intro J0;[reflexivity|]. cbn [filter].
     rewrite (proj2 (containsb_true_iff _ _) (proj1 (proj2 (L Y (J0 Y (in_eq _ _)))))).
     rewrite IH;auto. intros A0 I0;apply J0;right;auto. }
   apply Keep,incl_refl. }
 rewrite Z in Cap. unfold M in Cap. rewrite !app_length in Cap.
 unfold pair,ct. lia.
Qed.
Print Assumptions shared_cut.
