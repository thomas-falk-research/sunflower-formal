(** Whole exceptional star at degree 15. All other degrees still have
    one debit per incidence. *)
Require Export Nine Catalogue15 StarCost StarRows.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.

Definition loss10 n := if (n<=?13)%nat then 1334 else if (n=?15)%nat then 1360 else 1344.
Definition losses10 F x := loss10 (length (starF x F)).

Theorem bound15 F x : Regular 4 F -> In x (points F) ->
 length (starF x F)=15%nat -> splitb F x=false ->
 tally (fun R=>local15 F R x) (starF x F)<=848.
Proof.
 intros U I D E. destruct (Z_le_gt_dec (tally (fun R=>local15 F R x) (starF x F)) 848);auto.
 exfalso. apply (catalogue15 F x U I D E). intro W.
 pose proof (cost_from_book F x U D W);lia.
Qed.

Lemma star_exception F x : Regular 4 F -> in_band F -> In x (points F) -> splitb F x=false ->
 512*(Energy.deg F x-14)<=ext_account F x+losses10 F x.
Proof.
 intros U B I E. specialize (B x I). unfold losses10,ext_account,Energy.deg,mass in *.
 assert (A:length (starF x F)=13%nat \/ length (starF x F)=14%nat \/
    length (starF x F)=15%nat \/ length (starF x F)=16%nat) by lia.
 unfold pay4. rewrite E. unfold charge.
 destruct A as [A|[A|[A|A]]];rewrite A;cbn [loss10 Nat.eqb Nat.leb].
 - rewrite (tally_const _ _ (-142)) by (intros;reflexivity). unfold mass. rewrite A;lia.
 - rewrite (tally_const _ _ (-96)) by (intros;reflexivity). unfold mass. rewrite A;lia.
 - pose proof (bound15 F x U I A E) as T.
   assert (N:forall L,tally (fun R=> -local15 F R x) L= -tally (fun R=>local15 F R x) L).
   { intro L;induction L;cbn [tally];lia. }
   rewrite N;lia.
 - rewrite (tally_const _ _ (-20)) by (intros;reflexivity). unfold mass. rewrite A;lia.
Qed.

Theorem star_bound F : Regular 4 F -> in_band F ->
 512*(4*mass F-14*mass (points F))+64*mass (full_rows F)<=
 tally (losses10 F) (exceptions F).
Proof.
 intros U B.
 assert (G:forall X,incl X (points F) ->
  512*(tally (Energy.deg F) X-14*mass X)<=
  tally (ext_account F) X+tally (losses10 F) (filter (fun x=>negb (splitb F x)) X)).
 { induction X as [|x X IH];intro J;[reflexivity|].
   specialize (IH (fun a I=>J _ (or_intror I))). specialize (J _ (in_eq _ _)).
   cbn [tally filter]. destruct (splitb F x) eqn:E;cbn [negb tally].
   - pose proof (ext_account_split _ _ U B J E). unfold mass in *. cbn [length]. lia.
   - pose proof (star_exception _ _ U B J E). unfold mass in *. cbn [length]. lia. }
 specialize (G _ (incl_refl _)). fold (exceptions F) in G.
 rewrite (incidence_budget _ _ U) in G. pose proof (star_total _ U B). lia.
Qed.

Lemma star_max F X : in_band F -> incl X (points F) ->
 tally (losses10 F) X<=1360*mass X.
Proof.
 intros B. induction X as [|x X IH];intro J;[reflexivity|].
 specialize (IH (fun a I=>J _ (or_intror I))). specialize (B x (J _ (in_eq _ _))).
 cbn [tally]. unfold Energy.deg,mass in *. cbn [length]. rewrite Nat2Z.inj_succ.
 assert (P:losses10 F x<=1360).
 { unfold losses10,loss10. destruct (length (starF x F)<=?13)%nat,(length (starF x F)=?15)%nat;lia. }
 lia.
Qed.

Theorem ten_bound F : Regular 4 F -> in_band F ->
 512*(4*mass F-14*mass (points F))+64*mass (full_rows F)<=1360*mass (exceptions F).
Proof.
 intros U B. eapply Z.le_trans;[apply star_bound;auto|].
 apply star_max;auto. intros x J;apply exceptional_points in J;tauto.
Qed.

Theorem at_least_ten F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (points F)=18 -> 10<=mass (exceptions F).
Proof.
 intros U L B P. pose proof (ten_bound F U B).
 assert (mass F=69) by (unfold mass;rewrite L;auto).
 assert (0<=mass (full_rows F)) by (unfold mass;lia). lia.
Qed.

Corollary no_nine F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (points F)=18 -> mass (exceptions F)=9 -> False.
Proof. intros U L B S E. pose proof (at_least_ten _ U L B S);lia. Qed.

Corollary ten_full_limit F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (points F)=18 -> mass (exceptions F)=10 -> mass (full_rows F)<=20.
Proof.
 intros U L B P E. pose proof (ten_bound F U B).
 assert (mass F=69) by (unfold mass;rewrite L;auto). lia.
Qed.

Theorem mean_with_nine F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (exceptions F)<=9 -> total_meetings F<=42*mass F.
Proof.
 intros U L B T. destruct (Z_le_gt_dec (total_meetings F) (42*mass F));auto.
 destruct (band_obstruction _ U L B ltac:(lia)) as [S _].
 pose proof (at_least_ten _ U L B S);lia.
Qed.

Definition ten_frontier F := nine_frontier F /\ (in_band F ->
 10<=mass (exceptions F) /\
 12288+64*mass (full_rows F)<=tally (losses10 F) (exceptions F)).

Theorem ten_reduction : mean42_at69 <-> forall F, ~ten_frontier F.
Proof.
 rewrite nine_reduction. split.
 - intros N F [H _];exact (N F H).
 - intros N F H. apply (N F). split;auto. intro B.
   destruct H as [[[[[[[(U&L&_) (_&_&_&_&W)] _] _] _] _] _] _]. destruct (W B) as [S _].
   split;[apply at_least_ten;auto|].
   pose proof (star_bound _ U B).
   assert (mass F=69) by (unfold mass;rewrite L;auto). lia.
Qed.
Corollary conditional_ten68 : IotaAtMost 4 27 -> (forall F,~ten_frontier F) -> GAtMost 4 68.
Proof. intros I H. apply (conditional_nine68 I). apply nine_reduction,ten_reduction,H. Qed.
Print Assumptions bound15.
Print Assumptions star_bound.
Print Assumptions ten_bound.
Print Assumptions no_nine.
Print Assumptions ten_full_limit.
Print Assumptions at_least_ten.
Print Assumptions mean_with_nine.
Print Assumptions ten_reduction.
Print Assumptions conditional_ten68.
