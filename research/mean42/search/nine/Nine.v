(** One uniform inequality for all exceptional degrees in the band. *)
Require Export Eight TriRows.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.

Definition loss n :=
 208*(Z.of_nat n-14)+Z.of_nat n*debit (n-8)%nat.
Definition losses F x := loss (length (starF x F)).

Lemma tri_exception F x : splitb F x=false ->
 208*(Energy.deg F x-14)=ext_account F x+losses F x.
Proof.
 intro E. unfold losses,loss,ext_account,Energy.deg,mass.
 rewrite (tally_const _ _ (-debit (length (starF x F)-8)%nat)).
 - unfold mass;ring.
 - intros R J. unfold pay4. rewrite E;reflexivity.
Qed.

Theorem tri_bound F : Regular 4 F -> in_band F ->
 208*(4*mass F-14*mass (points F))+48*mass (full_rows F)<=
 tally (losses F) (exceptions F).
Proof.
 intros U B.
 assert (G:forall X,incl X (points F) ->
  208*(tally (Energy.deg F) X-14*mass X)<=
  tally (ext_account F) X+tally (losses F) (filter (fun x=>negb (splitb F x)) X)).
 { induction X as [|x X IH];intro J;[reflexivity|].
   specialize (IH (fun a I=>J _ (or_intror I))). specialize (J _ (in_eq _ _)).
   cbn [tally filter]. destruct (splitb F x) eqn:E;cbn [negb tally].
   - pose proof (ext_account_split _ _ U B J E). unfold mass in *. cbn [length]. lia.
   - pose proof (tri_exception _ _ E). unfold mass in *. cbn [length]. lia. }
 specialize (G _ (incl_refl _)). fold (exceptions F) in G.
 rewrite (incidence_budget _ _ U) in G. pose proof (mix_total _ U B). lia.
Qed.

Lemma tri_max F X : in_band F -> incl X (points F) ->
 tally (losses F) X<=613*mass X.
Proof.
 intros B. induction X as [|x X IH];intro J;[reflexivity|].
 specialize (IH (fun a I=>J _ (or_intror I))). specialize (B x (J _ (in_eq _ _))).
 cbn [tally]. unfold Energy.deg,mass in *. cbn [length]. rewrite Nat2Z.inj_succ.
 assert (P:losses F x<=613).
 { unfold losses. assert (A:length (starF x F)=13%nat \/ length (starF x F)=14%nat \/
    length (starF x F)=15%nat \/ length (starF x F)=16%nat) by lia.
   destruct A as [A|[A|[A|A]]];rewrite A;vm_compute;discriminate. }
 lia.
Qed.

Theorem nine_bound F : Regular 4 F -> in_band F ->
 208*(4*mass F-14*mass (points F))+48*mass (full_rows F)<=613*mass (exceptions F).
Proof.
 intros U B. eapply Z.le_trans;[apply tri_bound;auto|].
 apply tri_max;auto. intros x J;apply exceptional_points in J;tauto.
Qed.

Theorem at_least_nine F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (points F)=18 -> 9<=mass (exceptions F).
Proof.
 intros U L B P. pose proof (nine_bound F U B).
 assert (mass F=69) by (unfold mass;rewrite L;auto).
 assert (0<=mass (full_rows F)) by (unfold mass;lia). lia.
Qed.

Corollary no_eight F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (points F)=18 -> mass (exceptions F)=8 -> False.
Proof. intros U L B S E. pose proof (at_least_nine _ U L B S);lia. Qed.

Corollary nine_full_limit F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (points F)=18 -> mass (exceptions F)=9 -> mass (full_rows F)<=10.
Proof.
 intros U L B P E. pose proof (nine_bound F U B).
 assert (mass F=69) by (unfold mass;rewrite L;auto). lia.
Qed.

Theorem mean_with_eight F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (exceptions F)<=8 -> total_meetings F<=42*mass F.
Proof.
 intros U L B T. destruct (Z_le_gt_dec (total_meetings F) (42*mass F));auto.
 destruct (band_obstruction _ U L B ltac:(lia)) as [S _].
 pose proof (at_least_nine _ U L B S);lia.
Qed.

Definition nine_frontier F := eight_frontier F /\ (in_band F ->
 9<=mass (exceptions F) /\
 4992+48*mass (full_rows F)<=tally (losses F) (exceptions F)).

Theorem nine_reduction : mean42_at69 <-> forall F, ~nine_frontier F.
Proof.
 rewrite eight_reduction. split.
 - intros N F [H _];exact (N F H).
 - intros N F H. apply (N F). split;auto. intro B.
   destruct H as [[[[[[(U&L&_) (_&_&_&_&W)] _] _] _] _] _]. destruct (W B) as [S _].
   split;[apply at_least_nine;auto|].
   pose proof (tri_bound _ U B).
   assert (mass F=69) by (unfold mass;rewrite L;auto). lia.
Qed.
Corollary conditional_nine68 : IotaAtMost 4 27 -> (forall F,~nine_frontier F) -> GAtMost 4 68.
Proof. intros I H. apply (conditional_eight68 I). apply eight_reduction,nine_reduction,H. Qed.
Print Assumptions tri_bound.
Print Assumptions nine_bound.
Print Assumptions no_eight.
Print Assumptions nine_full_limit.
Print Assumptions at_least_nine.
Print Assumptions mean_with_eight.
Print Assumptions nine_reduction.
Print Assumptions conditional_nine68.
