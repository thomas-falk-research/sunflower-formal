(** Sum the coloured costs by star, then by row. *)
Require Export ColourRows.
Import ListNotations. Local Open Scope Z_scope.
Lemma due_bound d k : 13<=Z.of_nat d<=16 -> (d<=k+8)%nat ->
 (1000+due k)*Z.of_nat d<=20020.
Proof.
 intros H G. unfold due.
 destruct (Nat.leb_spec 8 k), (Nat.leb_spec 7 k), (Nat.leb_spec 6 k);lia.
Qed.
Lemma inactive_bill F x : Regular 4 F -> in_band F -> In x (points F) ->
 splitb F x=false -> 1000*Energy.deg F x-20020<=col_account F x.
Proof.
 intros U B I H. specialize (B _ I).
 set (d:=length (starF x F)).
 assert (G:forall L,incl L (starF x F) ->
 (1000*Z.of_nat d-20020)*mass L<=
 Z.of_nat d*tally (fun R=>pay F R x) L).
 { induction L as [|R L IH];intro P;[unfold mass;cbn [length tally];ring_simplify;lia|].
   specialize (IH (fun a I=>P _ (or_intror I))). specialize (P R (in_eq _ _)).
   apply filter_In in P as [M X]. apply memb_true_iff in X.
   pose proof (due_bound d _ B (cost_floor _ _ _ U M X H)).
   unfold mass in *. cbn [tally length]. unfold pay at 1. rewrite H. nia. }
 specialize (G _ (incl_refl _)). change ((1000*Energy.deg F x-20020)*Energy.deg F x<=
    Energy.deg F x*col_account F x) in G. nia.
Qed.
Lemma colour_total F : Regular 4 F -> in_band F ->
 tally (col_account F) (points F)<=0.
Proof.
 intros U B. set (w:=fun x R=>if memb x R then pay F R x else 0).
 assert (A:tally (col_account F) (points F)=tally (fun x=>tally (w x) F) (points F)).
 { apply sum_same. intros x J. unfold col_account,starF,w.
   assert (T:forall L, tally (fun R=>pay F R x) (filter (memb x) L)=tally (w x) L).
   { induction L as [|R L IH];[reflexivity|]. cbn [filter tally]. unfold w in *.
     destruct (memb x R);cbn [tally];lia. }
   apply T. }
 rewrite A,tally_exchange. replace 0 with (mass F*0) by ring. apply sum_below.
 intros R I. unfold w. rewrite (incidence_tally 4 F R (pay F R)) by auto.
 apply colour_row;auto.
Qed.
Theorem colour_compatibility F : Regular 4 F -> in_band F ->
 4000*mass F-14282*mass (points F)<=5738*mass (exceptions F).
Proof.
 intros U B.
 assert (G:forall X,incl X (points F) ->
  1000*tally (Energy.deg F) X-14282*mass X<=
  tally (col_account F) X+5738*mass (filter (fun x=>negb (splitb F x)) X)).
 { induction X as [|x X IH];intro J;[reflexivity|].
   specialize (IH (fun a I=>J _ (or_intror I))). specialize (J _ (in_eq _ _)).
   cbn [tally filter]. destruct (splitb F x) eqn:E;cbn [negb].
   - pose proof (col_account_split _ _ U J E). unfold mass in *. cbn [length]. lia.
   - pose proof (inactive_bill _ _ U B J E). unfold mass in *. cbn [length]. lia. }
 specialize (G _ (incl_refl _)). fold (exceptions F) in G.
 rewrite (incidence_budget _ _ U) in G. pose proof (colour_total _ U B). lia.
Qed.
Theorem at_least_four F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (points F)=18 -> 4<=mass (exceptions F).
Proof.
 intros U L B S. pose proof (colour_compatibility _ U B).
 assert (mass F=69) by (unfold mass;rewrite L;auto). lia.
Qed.
Theorem mean_with_three F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (exceptions F)<=3 -> total_meetings F<=42*mass F.
Proof.
 intros U L B T. destruct (Z_le_gt_dec (total_meetings F) (42*mass F));auto.
 destruct (band_obstruction _ U L B ltac:(lia)) as [S _].
 pose proof (at_least_four _ U L B S);lia.
Qed.
Definition colour_frontier F := frontier69 F /\
 (in_band F -> 4<=mass (exceptions F) /\
  (forall x, In x (exceptions F) -> (mx F x<=8)%nat) /\
  5760+108*mass (overlaps F)<=414*tally (Energy.deg F) (exceptions F)-3360*mass (exceptions F)).
Theorem colour_reduction : mean42_at69 <-> forall F, ~colour_frontier F.
Proof.
 rewrite reduction. split.
 - intros N F [H _];exact (N F H).
 - intros N F H. apply (N F). split;auto. intro B.
   destruct H as [(U&L&_) (_&_&_&_&W)]. destruct (W B) as [S _].
   split;[apply at_least_four;auto|]. split.
   + intros x I. apply split_peak;auto. apply exceptional_points in I;tauto.
   + pose proof (compatibility _ U B). assert (mass F=69) by (unfold mass;rewrite L;auto). lia.
Qed.
From Sunflower Require Import IotaRate.
Corollary conditional_colour68 : IotaAtMost 4 27 -> (forall F,~colour_frontier F) -> GAtMost 4 68.
Proof. intros I H. apply conditional68_via_mean;[exact I|apply colour_reduction,H]. Qed.
Print Assumptions colour_compatibility.
Print Assumptions at_least_four.
Print Assumptions mean_with_three.
Print Assumptions colour_reduction.
Print Assumptions conditional_colour68.
