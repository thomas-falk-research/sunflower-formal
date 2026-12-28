(** The reduced neighbourhood price and the tetrahedral correction
    cannot be incurred at the same point. *)
Require Export FacePeak Six.
Import ListNotations. Local Open Scope nat_scope.

Theorem four_chosen F x : Regular 4 F -> 9<=length (starF x F) ->
 length (chosen F x)<=4.
Proof.
 intros U H. rewrite <- (map_length (strip x)). apply (four_bounded_faces _ _ (Lx_reg x F U)).
 - rewrite Lx_eq,map_length;lia.
 - pose proof (SetNoDup_NoDup (proj1 (proj2 (Lx_reg x F U)))) as N.
   rewrite Lx_eq in N. unfold chosen. revert N. generalize (starF x F).
   intros L. induction L as [|R L IH];[constructor|]. cbn [map filter]. intro G.
   inversion G;subst. destruct (qualifies F R x);[|apply IH;auto].
   constructor;[|apply IH;auto]. intro J. apply in_map_iff in J as (A&E&I).
   apply filter_In in I. apply H2,in_map_iff. exists A;tauto.
 - intros A I. apply in_map_iff in I as (R&<-&I). apply filter_In in I as [J E].
   apply filter_In in J as [I X]. apply memb_true_iff in X.
   exact (proj2 (bounded_shape _ _ _ U I X E)).
Qed.

Definition narrow F x := filter (fun R=>k F R x <? 6) (starF x F).
Lemma star_member F x R : In R (starF x F) -> In R F /\ In x R.
Proof. intro I. apply filter_In in I as [I X]. apply memb_true_iff in X;auto. Qed.

Lemma narrow_star F x R : Regular 4 F -> 13<=length (starF x F) ->
 splitb F x=false -> In R (narrow F x) ->
 length (starF x F)=13 /\ s F R x=8 /\ k F R x=5.
Proof.
 intros U D E I. apply filter_In in I as [I B]. apply Nat.ltb_lt in B.
 destruct (star_member _ _ _ I) as [J X].
 pose proof (proj1 (local_link _ _ _ U J X)).
 pose proof (split_peak _ _ U E).
 pose proof (dec_sum (strip x R) (Lx x F)) as K.
 change (s F R x+k F R x=length (Lx x F)) in K. rewrite Lx_eq,map_length in K. lia.
Qed.

Theorem exclusive_charges F x : Regular 4 F -> 13<=length (starF x F) ->
 splitb F x=false -> narrow F x<>[] ->
 length (narrow F x)<=5 /\ chosen F x=[] /\ length (starF x F)=13.
Proof.
 intros U D E N.
 assert (J:exists R, In R (narrow F x)) by
    (destruct (narrow F x);[contradiction|eauto using in_eq]).
 destruct J as [R J].
 destruct (narrow_star _ _ _ U D E J) as (G&P&K).
 apply filter_In in J as [J _]. destruct (star_member _ _ _ J) as [I X].
 pose proof (Lx_reg x F U) as V. pose proof (link_in _ _ _ I X) as Y.
 split.
 - rewrite <-(map_length (strip x)),<-K. unfold k.
   apply NoDup_incl_length.
   +
     unfold narrow. rewrite pull_rows with (p:=fun A=>length (touch A (Lx x F)) <? 6).
     apply NoDup_filter,SetNoDup_NoDup,V.
   + intros S H. apply in_map_iff in H as (B&<-&O).
     pose proof (narrow_star _ _ _ U D E O) as T.
     apply filter_In in O as [O _]. destruct (star_member _ _ _ O) as [A W].
     apply in_Meeting;split;[apply link_in;auto|].
     intro B1. assert (Z:In (strip x B) (miss (strip x R) (Lx x F))).
     { apply in_DisjointFrom;split;auto. apply link_in;auto. }
     pose proof (neighbour_side _ _ _ V Y Z) as L. unfold s,k in *. lia.
 - split;auto. destruct (chosen F x) as [|A Q] eqn:Z;auto.
   assert (T:In A (chosen F x)) by (rewrite Z;left;auto).
   apply filter_In in T as [T B]. destruct (star_member _ _ _ T) as [O W].
   destruct (bounded_shape _ _ _ U O W B) as (_&_&_&C&f&H&_).
   exfalso. exact (eight_no_tetra _ _ _ _ V ltac:(rewrite Lx_eq,map_length;auto) Y P H).
Qed.

Local Open Scope Z_scope.
Definition premium F x := 3*mass (narrow F x)+4*mass (chosen F x).
Definition below16 F x := (length (starF x F) <? 16)%nat.
Definition light F := filter (below16 F) (exceptions F).
Lemma premium_cap F x : Regular 4 F -> in_band F -> In x (points F) ->
 splitb F x=false -> premium F x <= if below16 F x then 16 else 0.
Proof.
 intros U B I E. specialize (B x I). unfold Energy.deg,mass in B.
 unfold premium,below16,mass. destruct (narrow F x) as [|R L] eqn:H.
 - destruct (Nat.ltb_spec (length (starF x F)) 16).
   + pose proof (four_chosen F x U ltac:(lia)). cbn [length];lia.
   + destruct (chosen F x) as [|A L] eqn:Q;[cbn;lia|].
     assert (J:In A (chosen F x)) by (rewrite Q;auto using in_eq).
     apply filter_In in J as [J T]. destruct (star_member _ _ _ J) as [Y X].
     exfalso. exact (high_impossible _ _ _ U Y X T ltac:(lia)).
 - destruct (exclusive_charges F x U ltac:(lia) E ltac:(rewrite H;discriminate)) as [P [G K]].
   rewrite H in P. rewrite G,K. cbn [length Nat.ltb Nat.leb] in *;lia.
Qed.
Check premium_cap. Print Assumptions premium_cap.
