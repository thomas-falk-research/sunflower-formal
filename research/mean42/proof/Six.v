(** Exclude even five exceptional points. No meeting
    threshold or intersecting-family hypothesis is needed. *)
Require Export ExteriorRows TetraCap.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.
Definition net_account F x := tally (fun R=>net F R x) (starF x F).
Lemma net_split F x : Regular 4 F -> In x (points F) -> splitb F x=true ->
 360*(Energy.deg F x-14)<=net_account F x.
Proof.
 intros U I H. eapply Z.le_trans;[apply (ext_account_split _ _ U I H)|].
 apply Z.eq_le_incl,sum_same. intros R J. unfold net,discount. rewrite H;lia.
Qed.
Lemma high_impossible F R x : Regular 4 F -> In R F -> In x R ->
 qualifies F R x=true -> (16<=length (starF x F))%nat -> False.
Proof.
 intros U I X E L. destruct (shape_facts _ _ _ U I X E) as [A B].
 pose proof (dec_sum (strip x R) (Lx x F)) as K.
 change (s F R x+k F R x=length (Lx x F))%nat in K. rewrite Lx_eq,map_length in K.
 pose proof (tetra_ceiling _ _ (Lx_reg x F U) (B ltac:(lia)) (ltac:(unfold s in *;lia))) as T.
 unfold k in A;lia.
Qed.
Definition reserve d := if (15=?d)%nat then 240 else 0.
Definition short d := (d=?13)%nat.
Definition expense d := 6720+(if short d then 27 else 0).
Lemma net_exception_exact F x : Regular 4 F -> in_band F -> In x (points F) ->
 splitb F x=false -> 360*Energy.deg F x-expense (length (starF x F))<=net_account F x.
Proof.
 intros U B I H. specialize (B _ I). set (d:=length (starF x F)).
 change (13<=Z.of_nat d<=16) in B.
 set (extra:=fun R=>if (15=?d)%nat && qualifies F R x then 60 else 0).
 assert (K:forall R,In R (starF x F) -> 360*Z.of_nat d-expense d+reserve d<=
    Z.of_nat d*(net F R x+extra R)).
 { intros R P. apply filter_In in P as [M X]. apply memb_true_iff in X.
   pose proof (cost_floor _ _ _ U M X H) as L. fold d in L.
   unfold net,pay4,discount,extra,reserve,expense,short. rewrite H.
   destruct (qualifies F R x) eqn:Q.
   - pose proof (high_impossible _ _ _ U M X Q) as V. fold d in V.
     pose proof (proj1 (shape_facts _ _ _ U M X Q)) as A.
     unfold debit. rewrite (proj2 (Nat.leb_le 8 (k F R x)) ltac:(lia) : (8<=?k F R x)%nat=true).
     destruct (Nat.eqb_spec d 13),(Nat.eqb_spec 15 d);cbn [andb];lia.
   - rewrite andb_false_r. unfold debit.
     destruct (Nat.eqb_spec d 13),(Nat.eqb_spec 15 d), (Nat.leb_spec 8 (k F R x)),
       (Nat.leb_spec 7 (k F R x)),(Nat.leb_spec 6 (k F R x));lia. }
 assert (G:forall L,incl L (starF x F) ->
 (360*Z.of_nat d-expense d+reserve d)*mass L<=
 Z.of_nat d*(tally (fun R=>net F R x) L+tally extra L)).
 { induction L as [|R L IH];intro P;[unfold mass;cbn [length tally];nia|].
   specialize (IH (fun a I=>P _ (or_intror I))). specialize (K _ (P R (in_eq _ _))).
   unfold mass in *. cbn [tally length]. rewrite Nat2Z.inj_succ;nia. }
 assert (S:tally extra (starF x F)<=reserve d).
 { unfold extra. rewrite sum_mark. unfold reserve. destruct (Nat.eqb_spec 15 d) as [D|D].
   - change (60*mass (chosen F x)<=240). pose proof (four_special _ x U ltac:(unfold d in *;lia)). unfold mass;lia.
   - replace (filter (fun R=>false && qualifies F R x) (starF x F)) with (@nil row).
     + unfold mass;cbn;lia.
     + generalize (starF x F). intro L. induction L;auto. }
 specialize (G _ (incl_refl _)).
 change (mass (starF x F)) with (Z.of_nat d) in G.
 change (360*Z.of_nat d-expense d<=tally (fun R=>net F R x) (starF x F)).
 nia.
Qed.
Lemma net_exception F x : Regular 4 F -> in_band F -> In x (points F) ->
 splitb F x=false -> 360*Energy.deg F x-6747<=net_account F x.
Proof.
 intros U B I H. pose proof (net_exception_exact _ _ U B I H).
 unfold expense in *. destruct (short _);lia.
Qed.
Definition whole F := forallb (fun x=>negb (splitb F x)).
Definition full_rows F := filter (whole F) F.
Definition low_exception F := filter (fun x=>short (length (starF x F))) (exceptions F).
Lemma whole_cost F R : Regular 4 F -> In R F -> whole F R=true ->
 tally (net F R) R<= -240.
Proof.
 intros U I H. unfold whole in H. rewrite forallb_forall in H.
 assert (G:tally (net F R) R<=mass R*(-60)).
 { apply sum_below. intros x J. specialize (H _ J). apply negb_true_iff in H.
   pose proof (discount_ok F R x). unfold net,pay4. rewrite H. unfold debit.
   destruct (Nat.leb_spec 8 (k F R x)),(Nat.leb_spec 7 (k F R x)),
    (Nat.leb_spec 6 (k F R x));lia. }
 unfold mass in G. rewrite (proj1 (member_size _ _ U _ I)) in G. lia.
Qed.
Lemma net_total_exact F : Regular 4 F -> in_band F ->
 tally (net_account F) (points F)<= -240*mass (full_rows F).
Proof.
 intros U B. set (w:=fun x R=>if memb x R then net F R x else 0).
 assert (A:tally (net_account F) (points F)=tally (fun x=>tally (w x) F) (points F)).
 { apply sum_same. intros x J. unfold net_account,starF,w.
   assert (T:forall L, tally (fun R=>net F R x) (filter (memb x) L)=tally (w x) L).
   { induction L as [|R L IH];[reflexivity|]. cbn [filter tally]. unfold w in *.
     destruct (memb x R);cbn [tally];lia. }
   apply T. }
 rewrite A,tally_exchange. unfold full_rows. rewrite <-sum_mark. apply sum_lte.
 intros R I. unfold w. rewrite (incidence_tally 4 F R (net F R)) by auto.
 destruct (whole F R) eqn:E;[apply whole_cost|apply net_row];auto.
Qed.
Lemma net_total F : Regular 4 F -> in_band F ->
 tally (net_account F) (points F)<=0.
Proof. intros U B. pose proof (net_total_exact _ U B). unfold mass in *;lia. Qed.
Theorem distribution_bound F : Regular 4 F -> in_band F ->
 1440*mass F-5040*mass (points F)+240*mass (full_rows F)<=
 1680*mass (exceptions F)+27*mass (low_exception F).
Proof.
 intros U B.
 assert (G:forall X,incl X (points F) ->
  let Y:=filter (fun x=>negb (splitb F x)) X in
  360*tally (Energy.deg F) X-5040*mass X<=
  tally (net_account F) X+1680*mass Y+
  27*mass (filter (fun x=>short (length (starF x F))) Y)).
 { induction X as [|x X IH];intro J;[reflexivity|].
   specialize (IH (fun a I=>J _ (or_intror I))). specialize (J _ (in_eq _ _)).
   cbv zeta in *. cbn [tally filter]. destruct (splitb F x) eqn:E;cbn [negb filter].
   - pose proof (net_split _ _ U J E). unfold mass in *. cbn [length]. lia.
   - pose proof (net_exception_exact _ _ U B J E) as K. unfold expense in K.
     destruct (short (length (starF x F)));unfold mass in *;cbn [length];lia. }
 specialize (G _ (incl_refl _)). cbv zeta in G. fold (exceptions F) in G. fold (low_exception F) in G.
 rewrite (incidence_budget _ _ U) in G. pose proof (net_total_exact _ U B). lia.
Qed.
Theorem six_full_limit F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (points F)=18 -> mass (exceptions F)=6 -> mass (full_rows F)<=6.
Proof.
 intros U L B S E. pose proof (distribution_bound _ U B).
 assert (G:mass (low_exception F)<=mass (exceptions F)).
 { unfold mass,low_exception. apply Nat2Z.inj_le,filter_length_le. }
 assert (mass F=69) by (unfold mass;rewrite L;auto). lia.
Qed.
Theorem exterior_compatibility F : Regular 4 F -> in_band F ->
 1440*mass F-5040*mass (points F)<=1707*mass (exceptions F).
Proof.
 intros U B.
 assert (G:forall X,incl X (points F) ->
  360*tally (Energy.deg F) X-5040*mass X<=
  tally (net_account F) X+1707*mass (filter (fun x=>negb (splitb F x)) X)).
 { induction X as [|x X IH];intro J;[reflexivity|].
   specialize (IH (fun a I=>J _ (or_intror I))). specialize (J _ (in_eq _ _)).
   cbn [tally filter]. destruct (splitb F x) eqn:E;cbn [negb].
   - pose proof (net_split _ _ U J E). unfold mass in *. cbn [length]. lia.
   - pose proof (net_exception _ _ U B J E). unfold mass in *. cbn [length]. lia. }
 specialize (G _ (incl_refl _)). fold (exceptions F) in G.
 rewrite (incidence_budget _ _ U) in G. pose proof (net_total _ U B). lia.
Qed.
Theorem at_least_six F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (points F)=18 -> 6<=mass (exceptions F).
Proof.
 intros U L B S. pose proof (exterior_compatibility _ U B).
 assert (mass F=69) by (unfold mass;rewrite L;auto). lia.
Qed.
Theorem mean_with_five F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (exceptions F)<=5 -> total_meetings F<=42*mass F.
Proof.
 intros U L B T. destruct (Z_le_gt_dec (total_meetings F) (42*mass F));auto.
 destruct (band_obstruction _ U L B ltac:(lia)) as [S _].
 pose proof (at_least_six _ U L B S);lia.
Qed.
Definition six_frontier F := frontier69 F /\
 (in_band F -> 6<=mass (exceptions F) /\
  (forall x, In x (exceptions F) -> (mx F x<=8)%nat) /\
  5760+108*mass (overlaps F)<=414*tally (Energy.deg F) (exceptions F)-3360*mass (exceptions F)).
Theorem six_reduction : mean42_at69 <-> forall F, ~six_frontier F.
Proof.
 rewrite reduction. split.
 - intros N F [H _];exact (N F H).
 - intros N F H. apply (N F). split;auto. intro B.
   destruct H as [(U&L&_) (_&_&_&_&W)]. destruct (W B) as [S _].
   split;[apply at_least_six;auto|]. split.
   + intros x I. apply split_peak;auto. apply exceptional_points in I;tauto.
   + pose proof (compatibility _ U B). assert (mass F=69) by (unfold mass;rewrite L;auto). lia.
Qed.
Corollary no_five F : Regular 4 F -> length F=69%nat ->
 in_band F -> mass (points F)=18 -> mass (exceptions F)=5 -> False.
Proof. intros U L B S E. pose proof (at_least_six _ U L B S). lia. Qed.
Corollary no_four F : Regular 4 F -> length F=69%nat ->
 in_band F -> mass (points F)=18 -> mass (exceptions F)=4 -> False.
Proof. intros U L B S E. pose proof (at_least_six _ U L B S). lia. Qed.
Corollary conditional_six68 : IotaAtMost 4 27 -> (forall F,~six_frontier F) -> GAtMost 4 68.
Proof. intros I H. apply conditional68_via_mean;[exact I|apply six_reduction,H]. Qed.
Check exterior_compatibility. Print Assumptions exterior_compatibility.
Check at_least_six. Print Assumptions at_least_six.
Check no_five. Print Assumptions no_five.
Check no_four. Print Assumptions no_four.
Check mean_with_five. Print Assumptions mean_with_five.
Check six_reduction. Print Assumptions six_reduction.
Check conditional_six68. Print Assumptions conditional_six68.
Check distribution_bound. Print Assumptions distribution_bound.
Check six_full_limit. Print Assumptions six_full_limit.

(** Only twelve incidences can be missing from the degree-16 ceiling.
    The 27-unit premium for degree 13 cannot pay for one more full row. *)
Theorem full_row_budget F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (points F)=18 -> 36+mass (full_rows F)<=7*mass (exceptions F).
Proof.
 intros U L B S.
 assert (G:forall X,incl X (points F) ->
  let Y:=filter (fun x=>negb (splitb F x)) X in
  tally (Energy.deg F) X+3*mass (filter (fun x=>short (length (starF x F))) Y)<=16*mass X).
 { induction X as [|x X IH];intro J;[reflexivity|].
   specialize (IH (fun a I=>J _ (or_intror I))). specialize (J _ (in_eq _ _)).
   pose proof (B _ J) as E. cbv zeta in *. cbn [tally filter].
   destruct (splitb F x);cbn [negb filter];unfold short,Energy.deg,mass in *;
    destruct (Nat.eqb_spec (length (starF x F)) 13);cbn [length];lia. }
 specialize (G _ (incl_refl _)). cbv zeta in G. fold (exceptions F) in G. fold (low_exception F) in G.
 rewrite (incidence_budget _ _ U) in G. pose proof (distribution_bound _ U B).
 assert (mass F=69) by (unfold mass;rewrite L;auto). lia.
Qed.
Check full_row_budget. Print Assumptions full_row_budget.
