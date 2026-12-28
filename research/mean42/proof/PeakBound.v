(** Three alternate incidence bounds. At six exceptions they force
    saturation at every exceptional point and exclude full rows. *)
Require Export PeakRows.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.

Definition loss mode n :=
 600*(Z.of_nat n-14)+Z.of_nat n*debit mode (n-8)%nat.
Definition losses mode F x := loss mode (length (starF x F)).

Lemma peak_exception mode F x : splitb F x=false ->
 600*(Energy.deg F x-14)=ext_account mode F x+losses mode F x.
Proof.
 intro E. unfold losses,loss,ext_account,Energy.deg,mass.
 rewrite (tally_const _ _ (-debit mode (length (starF x F)-8)%nat)).
 - unfold mass;ring.
 - intros R J. unfold pay4. rewrite E;reflexivity.
Qed.

Theorem peak_bound mode F : Regular 4 F -> in_band F ->
 600*(4*mass F-14*mass (points F))+304*mass (full_rows F)<=
 tally (losses mode F) (exceptions F).
Proof.
 intros U B.
 assert (G:forall X,incl X (points F) ->
  600*(tally (Energy.deg F) X-14*mass X)<=
  tally (ext_account mode F) X+tally (losses mode F) (filter (fun x=>negb (splitb F x)) X)).
 { induction X as [|x X IH];intro J;[reflexivity|].
   specialize (IH (fun a I=>J _ (or_intror I))). specialize (J _ (in_eq _ _)).
   cbn [tally filter]. destruct (splitb F x) eqn:E;cbn [negb tally].
   - pose proof (ext_account_split mode _ _ U B J E). unfold mass in *. cbn [length]. lia.
   - pose proof (peak_exception mode _ _ E). unfold mass in *. cbn [length]. lia. }
 specialize (G _ (incl_refl _)). fold (exceptions F) in G.
 rewrite (incidence_budget _ _ U) in G. pose proof (peak_total mode _ U B). lia.
Qed.

(** Either no incidences are missing from the ceiling, one or two
    points miss one, or one point misses two. *)
Lemma small_deficit F X : in_band F -> incl X (points F) ->
 let t:=16*mass X-tally (Energy.deg F) X in
 0<=t /\ (t<=2 ->
 (t=0 /\ tally (losses TopBook F) X=2416*mass X /\
  tally (losses MiddleBook F) X=2448*mass X /\ tally (losses LowBook F) X=2448*mass X) \/
 (1<=t /\ tally (losses MiddleBook F) X=2448*mass X-408*t) \/
 (t=2 /\ tally (losses LowBook F) X=2448*mass X-348)).
Proof.
 intros B. induction X as [|x X IH];intro J;[split;[reflexivity|intro;left;repeat split;reflexivity]|].
 specialize (IH (fun a I=>J _ (or_intror I))). specialize (J _ (in_eq _ _)).
 specialize (B _ J). cbv zeta in *. cbn [tally]. unfold Energy.deg,losses,mass in *.
 cbn [length]. rewrite Nat2Z.inj_succ.
 assert (A:length (starF x F)=13%nat \/ length (starF x F)=14%nat \/
    length (starF x F)=15%nat \/ length (starF x F)=16%nat) by lia.
 destruct A as [A|[A|[A|A]]];rewrite A;
   repeat match goal with |- context [loss ?mode ?n] => let a:=eval compute in (loss mode n) in change (loss mode n) with a end;lia.
Qed.

Theorem six_saturated F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (points F)=18 -> mass (exceptions F)=6 ->
 tally (Energy.deg F) (exceptions F)=96 /\ mass (full_rows F)=0.
Proof.
 intros U L B S E. pose proof (six_degrees _ U L B S E).
 assert (I:incl (exceptions F) (points F)) by (intros x J;apply exceptional_points in J;tauto).
 pose proof (small_deficit _ _ B I).
 pose proof (peak_bound LowBook _ U B).
 pose proof (peak_bound MiddleBook _ U B).
 pose proof (peak_bound TopBook _ U B).
 assert (mass F=69) by (unfold mass;rewrite L;auto).
 assert (0<=mass (full_rows F)) by (unfold mass;lia). unfold deficit in *. lia.
Qed.

Lemma degree_cap F X : in_band F -> incl X (points F) ->
 tally (Energy.deg F) X<=16*mass X /\
 (tally (Energy.deg F) X=16*mass X -> forall x,In x X -> Energy.deg F x=16).
Proof.
 intros B. induction X as [|a X IH];intro J.
 - split;[reflexivity|intros _ x H;contradiction].
 - specialize (IH (fun b I=>J _ (or_intror I))). specialize (B a (J _ (in_eq _ _))).
   cbn [tally]. unfold mass in *. cbn [length]. rewrite Nat2Z.inj_succ.
   split;[lia|]. intros E x [<-|I];[lia|apply (proj2 IH);auto;lia].
Qed.

Theorem six_rigid F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (points F)=18 -> mass (exceptions F)=6 ->
 (forall x, In x (exceptions F) -> Energy.deg F x=16) /\ full_rows F=[].
Proof.
 intros U L B S E. destruct (six_saturated _ U L B S E) as [G J].
 assert (I:incl (exceptions F) (points F)) by (intros x K;apply exceptional_points in K;tauto).
 split;[apply (proj2 (degree_cap _ _ B I));lia|].
 unfold mass in J. destruct (full_rows F);[reflexivity|cbn [length] in J;lia].
Qed.

Definition rigid_six F := mass (exceptions F)=6 ->
 (forall x, In x (exceptions F) -> Energy.deg F x=16) /\ full_rows F=[].
Corollary mean_with_mixed_six F : Regular 4 F -> length F=69%nat ->
 in_band F -> ~rigid_six F -> total_meetings F<=42*mass F.
Proof.
 intros U L B N. destruct (Z_le_gt_dec (total_meetings F) (42*mass F));auto.
 destruct (band_obstruction _ U L B ltac:(lia)) as [S _].
 exfalso;apply N. intro E;apply six_rigid;auto.
Qed.
Definition peak_frontier F := face_frontier F /\ (in_band F -> rigid_six F).
Theorem peak_reduction : mean42_at69 <-> forall F, ~peak_frontier F.
Proof.
 rewrite face_reduction. split.
 - intros N F [H _];exact (N F H).
 - intros N F H. apply (N F). split;auto. intros B E.
   destruct H as [[[(U&L&_) (_&_&_&_&W)] _] _]. destruct (W B) as [S _].
   apply six_rigid;auto.
Qed.
Corollary conditional_peak68 : IotaAtMost 4 27 -> (forall F,~peak_frontier F) -> GAtMost 4 68.
Proof. intros I H. apply conditional68_via_mean;[exact I|apply peak_reduction,H]. Qed.
Check peak_bound. Print Assumptions peak_bound.
Check six_rigid. Print Assumptions six_rigid.
Check mean_with_mixed_six. Print Assumptions mean_with_mixed_six.
Check peak_reduction. Print Assumptions peak_reduction.
Check conditional_peak68. Print Assumptions conditional_peak68.
