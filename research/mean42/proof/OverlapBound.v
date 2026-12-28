(** The marked-neighbour inequality and the refined 18-point reduction. *)
Require Export MarkedRows.
Import ListNotations. Local Open Scope Z_scope.
Lemma adjusted_total F : Regular 4 F -> in_band F -> large_bad F ->
 tally (invoice F) (points F)<=0.
Proof.
 intros U B H. set (w:=fun x R=>if memb x R then improved F R x else 0).
 assert (A:tally (invoice F) (points F)=tally (fun x=>tally (w x) F) (points F)).
 { apply sum_same. intros x J. unfold invoice,starF,w.
   assert (T:forall L, tally (fun R=>improved F R x) (filter (memb x) L)=tally (w x) L).
   { induction L as [|R L IH];[reflexivity|]. cbn [filter tally]. unfold w in *.
     destruct (memb x R);cbn [tally];lia. }
   apply T. }
 rewrite A,tally_exchange. replace 0 with (mass F*0) by ring. apply sum_below.
 intros R I. unfold w. rewrite (incidence_tally 4 F R (improved F R)) by auto.
 apply improved_row;auto.
Qed.
Theorem marked_compatibility F : Regular 4 F -> in_band F -> large_bad F ->
 240*(4*mass F-14*mass (points F))
 <=389*tally (Energy.deg F) (exceptions F)-3360*mass (exceptions F).
Proof.
 intros U B H.
 assert (L:forall X,incl X (points F) ->
  let Y:=filter (fun x=>negb (splitb F x)) X in
  240*(tally (Energy.deg F) X-14*mass X)
  <=tally (invoice F) X + 389*tally (Energy.deg F) Y-3360*mass Y).
 { induction X as [|x X IH];intro J;[reflexivity|].
   specialize (IH (fun a I=>J _ (or_intror I))). specialize (J _ (in_eq _ _)).
   cbv zeta in *. cbn [tally filter]. destruct (splitb F x) eqn:E;cbn [negb tally].
   - pose proof (invoice_active _ _ U J E). unfold mass in *. cbn [length]. lia.
   - rewrite (invoice_other _ _ E). unfold mass in *. cbn [length]. lia. }
 specialize (L _ (incl_refl _)). cbv zeta in L. fold (exceptions F) in L.
 rewrite (incidence_budget _ _ U) in L. pose proof (adjusted_total _ U B H). lia.
Qed.
Lemma two_are_large F : in_band F -> strict18 F -> mass (exceptions F)=2 -> large_bad F.
Proof.
 intros B (_&_&G) S. destruct (G S) as [H _]. intros x J.
 assert (X:forall x,In x (exceptions F) -> Energy.deg F x<=16) by
  (intros y I;apply B;apply exceptional_points in I;tauto).
 unfold mass in S. destruct (exceptions F) as [|y [|z [|t P]]];try (cbn [length] in S;lia).
 pose proof (X y (or_introl eq_refl)). pose proof (X z (or_intror (or_introl eq_refl))).
 cbn [tally] in H. destruct J as [<-|[<-|[]]];lia.
Qed.
Theorem at_least_three F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (points F)=18 -> 3<=mass (exceptions F).
Proof.
 intros U L B S. pose proof (necessary18 _ U L B S) as P.
 pose proof (proj1 P). destruct (Z.eq_dec (mass (exceptions F)) 2) as [E|E];[|lia].
 pose proof (marked_compatibility _ U B (two_are_large _ B P E)).
 assert (T:tally (Energy.deg F) (exceptions F)<=mass (exceptions F)*16).
 { apply sum_below. intros x J. apply exceptional_points in J. apply B,J. }
 assert (mass F=69) by (unfold mass;rewrite L;auto). lia.
Qed.
Theorem mean_with_two F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (exceptions F)<=2 -> total_meetings F<=42*mass F.
Proof.
 intros U L B T. destruct (Z_le_gt_dec (total_meetings F) (42*mass F));auto.
 destruct (band_obstruction _ U L B ltac:(lia)) as [S _].
 pose proof (at_least_three _ U L B S);lia.
Qed.
Definition final_overlap F := pair_frontier F /\
 (in_band F -> 3<=mass (exceptions F)).
Theorem overlap_reduction : mean42_at69 <-> forall F, ~final_overlap F.
Proof.
 rewrite pair_reduction. split.
 - intros N F [H _];exact (N F H).
 - intros N F [H Q]. apply (N F). split;[split;assumption|]. intro B.
   destruct H as [(U&L&_) (_&_&_&_&W)]. apply at_least_three;auto. apply W,B.
Qed.
From Sunflower Require Import IotaRate.
Corollary conditional_overlap68 : IotaAtMost 4 27 -> (forall F,~final_overlap F) -> GAtMost 4 68.
Proof. intros I H. apply conditional68_via_mean;[exact I|apply overlap_reduction,H]. Qed.
Print Assumptions marked_compatibility.
Print Assumptions at_least_three.
Print Assumptions mean_with_two.
Print Assumptions overlap_reduction.
Print Assumptions conditional_overlap68.
