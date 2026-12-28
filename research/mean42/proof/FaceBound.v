(** The new cut preserves the sum of the exceptional degrees.
    The only surcharge is supported on degree thirteen. *)
Require Export FaceRows.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.

Lemma cut_debit F x : splitb F x=false ->
 ext_account F x = -36*Energy.deg F x-20*mass (narrow F x).
Proof.
 intro E. unfold ext_account,Energy.deg,narrow,mass. generalize (starF x F).
 intro L. induction L as [|R L IH];[reflexivity|].
 cbn [filter tally]. unfold pay4 in *. rewrite E in *. unfold debit in *.
 destruct (Nat.leb_spec 6 (k F R x)),(Nat.ltb_spec (k F R x) 6);
 cbn [length];lia.
Qed.

Lemma cut_low F x : Regular 4 F -> in_band F -> In x (points F) -> splitb F x=false ->
 20*mass (narrow F x)<=if short (length (starF x F)) then 100 else 0.
Proof.
 intros U B I E. specialize (B x I). unfold Energy.deg,mass in B.
 unfold short,mass. destruct (narrow F x) as [|R L] eqn:H.
 - destruct (Nat.eqb_spec (length (starF x F)) 13);cbn [length];lia.
 - destruct (exclusive_charges F x U ltac:(lia) E ltac:(rewrite H;discriminate)) as [P [_ K]].
   rewrite H in P. rewrite K. cbn [Nat.eqb];lia.
Qed.

Theorem face_bound F : Regular 4 F -> in_band F ->
 240*mass F-840*mass (points F)+36*mass (full_rows F)<=
 69*tally (Energy.deg F) (exceptions F)-840*mass (exceptions F)+25*mass (low_exception F).
Proof.
 intros U B.
 assert (G:forall X,incl X (points F) ->
  let Y:=filter (fun x=>negb (splitb F x)) X in
  240*tally (Energy.deg F) X-3360*mass X<=
  tally (ext_account F) X+276*tally (Energy.deg F) Y-3360*mass Y+
  100*mass (filter (fun x=>short (length (starF x F))) Y)).
 { induction X as [|x X IH];intro J;[reflexivity|].
   specialize (IH (fun a I=>J _ (or_intror I))). specialize (J _ (in_eq _ _)).
   cbv zeta in *. cbn [tally filter]. destruct (splitb F x) eqn:E;cbn [negb filter tally].
   - pose proof (ext_account_split _ _ U J E). unfold mass in *. cbn [length]. lia.
   - pose proof (cut_debit _ _ E). pose proof (cut_low _ _ U B J E).
     destruct (short (length (starF x F)));unfold mass in *;cbn [length];lia. }
 specialize (G _ (incl_refl _)). cbv zeta in G. fold (exceptions F) in G. fold (low_exception F) in G.
 rewrite (incidence_budget _ _ U) in G. pose proof (cut_total _ U B). lia.
Qed.

Definition deficit F := 16*mass (exceptions F)-tally (Energy.deg F) (exceptions F).
Theorem deficit_low F : in_band F -> 3*mass (low_exception F)<=deficit F.
Proof.
 intro B.
 assert (G:forall X,incl X (points F) ->
  tally (Energy.deg F) X+3*mass (filter (fun x=>short (length (starF x F))) X)<=16*mass X).
 { induction X as [|x X IH];intro J;[reflexivity|].
   specialize (IH (fun a I=>J _ (or_intror I))). specialize (J _ (in_eq _ _)).
   specialize (B _ J). cbn [tally filter]. unfold short,Energy.deg,mass in *.
   destruct (Nat.eqb_spec (length (starF x F)) 13);cbn [length];lia. }
 assert (I:incl (exceptions F) (points F)) by (intros x H;apply exceptional_points in H;tauto).
 specialize (G _ I). unfold deficit,low_exception;lia.
Qed.
Theorem face_band F : Regular 4 F -> length F=69%nat -> in_band F -> mass (points F)=18 ->
 1440+69*deficit F+36*mass (full_rows F)<=264*mass (exceptions F)+25*mass (low_exception F).
Proof.
 intros U L B S. pose proof (face_bound _ U B).
 assert (mass F=69) by (unfold mass;rewrite L;auto). unfold deficit. lia.
Qed.
Theorem six_degrees F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (points F)=18 -> mass (exceptions F)=6 ->
 94<=tally (Energy.deg F) (exceptions F) /\ mass (low_exception F)=0 /\
 2*deficit F+mass (full_rows F)<=4.
Proof.
 intros U L B S E. pose proof (face_band _ U L B S). pose proof (deficit_low _ B).
 unfold deficit,mass in *. lia.
Qed.

Definition face_frontier F := six_frontier F /\ (in_band F ->
 (1440+69*deficit F+36*mass (full_rows F)<=264*mass (exceptions F)+25*mass (low_exception F)) /\
 (mass (exceptions F)=6 -> 2*deficit F+mass (full_rows F)<=4)).
Theorem face_reduction : mean42_at69 <-> forall F, ~face_frontier F.
Proof.
 rewrite six_reduction. split.
 - intros N F [H _];exact (N F H).
 - intros N F H. apply (N F). split;auto. intro B.
   destruct H as [[(U&L&_) (_&_&_&_&W)] _]. destruct (W B) as [S _].
   split;[apply face_band;auto|]. intro E. apply (six_degrees _ U L B S E).
Qed.
Corollary conditional_faces68 : IotaAtMost 4 27 -> (forall F,~face_frontier F) -> GAtMost 4 68.
Proof. intros I H. apply conditional68_via_mean;[exact I|apply face_reduction,H]. Qed.
Check face_bound. Print Assumptions face_bound.
Check face_band. Print Assumptions face_band.
Check six_degrees. Print Assumptions six_degrees.
Check face_reduction. Print Assumptions face_reduction.
Check conditional_faces68. Print Assumptions conditional_faces68.
