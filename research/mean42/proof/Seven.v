(** The four visible tests in a row arise from the SAME four
    replacement flags. Consequently six exceptions cannot suffice. *)
Require Export SignalRows.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.

Lemma signal_exception F x : saturated F -> In x (exceptions F) ->
 1000*(Energy.deg F x-14)=ext_account F x+3984.
Proof.
 intros S I. specialize (S _ I). apply exceptional_points in I as [_ E].
 unfold ext_account. rewrite (tally_const _ _ (-124)).
 - change (1000*(Energy.deg F x-14)= -124*Energy.deg F x+3984). lia.
 - intros R J. unfold pay4. rewrite E;reflexivity.
Qed.

Lemma signal_whole F R : Regular 4 F -> In R F -> whole F R=true ->
 tally (pay4 F R) R<= -496.
Proof.
 intros U I H. unfold whole in H. rewrite forallb_forall in H.
 assert (G:tally (pay4 F R) R<=mass R*(-124)).
 { apply sum_below. intros x J. specialize (H _ J). apply negb_true_iff in H.
   unfold pay4. rewrite H. lia. }
 unfold mass in G. rewrite (proj1 (member_size _ _ U _ I)) in G. lia.
Qed.
Lemma signal_budget F : Regular 4 F -> in_band F -> saturated F ->
 tally (ext_account F) (points F)<= -496*mass (full_rows F).
Proof.
 intros U B S. set (w:=fun x R=>if memb x R then pay4 F R x else 0).
 assert (A:tally (ext_account F) (points F)=tally (fun x=>tally (w x) F) (points F)).
 { apply sum_same. intros x J. unfold ext_account,starF,w.
   assert (T:forall L, tally (fun R=>pay4 F R x) (filter (memb x) L)=tally (w x) L).
   { induction L as [|R L IH];[reflexivity|]. cbn [filter tally]. unfold w in *.
     destruct (memb x R);cbn [tally];lia. }
   apply T. }
 rewrite A,tally_exchange. unfold full_rows. rewrite <-sum_mark. apply sum_lte.
 intros R I. unfold w. rewrite (incidence_tally 4 F R (pay4 F R)) by auto.
 destruct (whole F R) eqn:E;[apply signal_whole|apply signal_row];auto.
Qed.
Theorem saturated_bound F : Regular 4 F -> in_band F -> saturated F ->
 1000*(4*mass F-14*mass (points F))+496*mass (full_rows F)<=3984*mass (exceptions F).
Proof.
 intros U B S.
 assert (G:forall X,incl X (points F) ->
  1000*(tally (Energy.deg F) X-14*mass X)<=
  tally (ext_account F) X+3984*mass (filter (fun x=>negb (splitb F x)) X)).
 { induction X as [|x X IH];intro J;[reflexivity|].
   specialize (IH (fun a I=>J _ (or_intror I))). specialize (J _ (in_eq _ _)).
   cbn [tally filter]. destruct (splitb F x) eqn:E;cbn [negb tally].
   - pose proof (ext_account_split _ _ U B J E). unfold mass in *. cbn [length]. lia.
   - pose proof (signal_exception F x S ltac:(apply exceptional_points;auto)).
     unfold mass in *. cbn [length]. lia. }
 specialize (G _ (incl_refl _)). fold (exceptions F) in G.
 rewrite (incidence_budget _ _ U) in G. pose proof (signal_budget _ U B S). lia.
Qed.

Theorem at_least_seven F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (points F)=18 -> 7<=mass (exceptions F).
Proof.
 intros U L B P. pose proof (at_least_six _ U L B P).
 destruct (Z.eq_dec (mass (exceptions F)) 6) as [E|E];[|lia].
 pose proof (saturated_bound F U B (proj1 (six_rigid _ U L B P E))).
 assert (mass F=69) by (unfold mass;rewrite L;auto).
 assert (0<=mass (full_rows F)) by (unfold mass;lia). lia.
Qed.

Corollary no_six F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (points F)=18 -> mass (exceptions F)=6 -> False.
Proof. intros U L B S E. pose proof (at_least_seven _ U L B S). lia. Qed.
Theorem mean_with_six F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (exceptions F)<=6 -> total_meetings F<=42*mass F.
Proof.
 intros U L B T. destruct (Z_le_gt_dec (total_meetings F) (42*mass F));auto.
 destruct (band_obstruction _ U L B ltac:(lia)) as [S _].
 pose proof (at_least_seven _ U L B S);lia.
Qed.

Definition seven_frontier F := peak_frontier F /\ (in_band F ->
 7<=mass (exceptions F) /\
 (saturated F -> 24000+496*mass (full_rows F)<=3984*mass (exceptions F))).
Theorem seven_reduction : mean42_at69 <-> forall F, ~seven_frontier F.
Proof.
 rewrite peak_reduction. split.
 - intros N F [H _];exact (N F H).
 - intros N F H. apply (N F). split;auto. intro B.
   destruct H as [[[[(U&L&_) (_&_&_&_&W)] _] _] _]. destruct (W B) as [S _].
   split;[apply at_least_seven;auto|].
   intro E. pose proof (saturated_bound _ U B E).
   assert (mass F=69) by (unfold mass;rewrite L;auto). lia.
Qed.
Corollary conditional_seven68 : IotaAtMost 4 27 -> (forall F,~seven_frontier F) -> GAtMost 4 68.
Proof. intros I H. apply conditional68_via_mean;[exact I|apply seven_reduction,H]. Qed.
Check saturated_bound. Print Assumptions saturated_bound.
Check at_least_seven. Print Assumptions at_least_seven.
Check no_six. Print Assumptions no_six.
Check mean_with_six. Print Assumptions mean_with_six.
Check seven_reduction. Print Assumptions seven_reduction.
Check conditional_seven68. Print Assumptions conditional_seven68.
