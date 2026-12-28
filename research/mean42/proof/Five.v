(** A strict improvement at four exceptional points. No meeting
    threshold or intersecting-family hypothesis is needed. *)
Require Export ExteriorRows.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.
Definition net_account F x := tally (fun R=>net F R x) (starF x F).
Lemma net_split F x : Regular 4 F -> In x (points F) -> splitb F x=true ->
 24000*(Energy.deg F x-14)<=net_account F x.
Proof.
 intros U I H. eapply Z.le_trans;[apply (ext_account_split _ _ U I H)|].
 apply Z.eq_le_incl,sum_same. intros R J. unfold net,discount. rewrite H;lia.
Qed.
Lemma debit_cap d k : 13<=Z.of_nat d<=16 -> (d<=k+8)%nat ->
 (24000+debit k)*Z.of_nat d<=479921.
Proof.
 intros H G. unfold debit.
 destruct (Nat.leb_spec 8 k),(Nat.leb_spec 7 k),(Nat.leb_spec 6 k);lia.
Qed.
Lemma net_exception F x : Regular 4 F -> in_band F -> In x (points F) ->
 splitb F x=false -> 24000*Energy.deg F x-479969<=net_account F x.
Proof.
 intros U B I H. specialize (B _ I). set (d:=length (starF x F)).
 change (13<=Z.of_nat d<=16) in B.
 set (extra:=fun R=>if (15<=?d)%nat && qualifies F R x then 12 else 0).
 assert (K:forall R,In R (starF x F) -> 24000*Z.of_nat d-479921<=
    Z.of_nat d*(net F R x+extra R)).
 { intros R P. apply filter_In in P as [M X]. apply memb_true_iff in X.
   pose proof (debit_cap d _ B (cost_floor _ _ _ U M X H)).
   unfold net,pay4,discount,extra. rewrite H.
   destruct (qualifies F R x) eqn:Q;rewrite ?andb_false_r,?andb_true_r;[|nia].
   destruct (Nat.leb_spec 15 d);[nia|]. rewrite (proj1 (shape_facts _ _ _ U M X Q)).
   change (debit 10) with 5994. lia. }
 assert (G:forall L,incl L (starF x F) ->
 (24000*Z.of_nat d-479921)*mass L<=
 Z.of_nat d*(tally (fun R=>net F R x) L+tally extra L)).
 { induction L as [|R L IH];intro P;[unfold mass;cbn [length tally];nia|].
   specialize (IH (fun a I=>P _ (or_intror I))). specialize (K _ (P R (in_eq _ _))).
   unfold mass in *. cbn [tally length]. rewrite Nat2Z.inj_succ;nia. }
 assert (S:tally extra (starF x F)<=48).
 { unfold extra. rewrite sum_mark. destruct (Nat.leb_spec 15 d) as [D|D].
   - change (12*mass (chosen F x)<=48). pose proof (four_special _ _ U D). unfold mass;lia.
   - replace (filter (fun R=>false && qualifies F R x) (starF x F)) with (@nil row).
     + reflexivity || (unfold mass;cbn;lia).
     + generalize (starF x F). intro L. induction L;auto. }
 specialize (G _ (incl_refl _)).
 change (mass (starF x F)) with (Z.of_nat d) in G.
 change (24000*Z.of_nat d-479969<=tally (fun R=>net F R x) (starF x F)).
 nia.
Qed.
Lemma net_total F : Regular 4 F -> in_band F ->
 tally (net_account F) (points F)<=0.
Proof.
 intros U B. set (w:=fun x R=>if memb x R then net F R x else 0).
 assert (A:tally (net_account F) (points F)=tally (fun x=>tally (w x) F) (points F)).
 { apply sum_same. intros x J. unfold net_account,starF,w.
   assert (T:forall L, tally (fun R=>net F R x) (filter (memb x) L)=tally (w x) L).
   { induction L as [|R L IH];[reflexivity|]. cbn [filter tally]. unfold w in *.
     destruct (memb x R);cbn [tally];lia. }
   apply T. }
 rewrite A,tally_exchange. replace 0 with (mass F*0) by ring. apply sum_below.
 intros R I. unfold w. rewrite (incidence_tally 4 F R (net F R)) by auto.
 apply net_row;auto.
Qed.
Theorem exterior_compatibility F : Regular 4 F -> in_band F ->
 96000*mass F-336000*mass (points F)<=143969*mass (exceptions F).
Proof.
 intros U B.
 assert (G:forall X,incl X (points F) ->
  24000*tally (Energy.deg F) X-336000*mass X<=
  tally (net_account F) X+143969*mass (filter (fun x=>negb (splitb F x)) X)).
 { induction X as [|x X IH];intro J;[reflexivity|].
   specialize (IH (fun a I=>J _ (or_intror I))). specialize (J _ (in_eq _ _)).
   cbn [tally filter]. destruct (splitb F x) eqn:E;cbn [negb].
   - pose proof (net_split _ _ U J E). unfold mass in *. cbn [length]. lia.
   - pose proof (net_exception _ _ U B J E). unfold mass in *. cbn [length]. lia. }
 specialize (G _ (incl_refl _)). fold (exceptions F) in G.
 rewrite (incidence_budget _ _ U) in G. pose proof (net_total _ U B). lia.
Qed.
Theorem at_least_five F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (points F)=18 -> 5<=mass (exceptions F).
Proof.
 intros U L B S. pose proof (exterior_compatibility _ U B).
 assert (mass F=69) by (unfold mass;rewrite L;auto). lia.
Qed.
Theorem mean_with_four F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (exceptions F)<=4 -> total_meetings F<=42*mass F.
Proof.
 intros U L B T. destruct (Z_le_gt_dec (total_meetings F) (42*mass F));auto.
 destruct (band_obstruction _ U L B ltac:(lia)) as [S _].
 pose proof (at_least_five _ U L B S);lia.
Qed.
Definition five_frontier F := frontier69 F /\
 (in_band F -> 5<=mass (exceptions F) /\
  (forall x, In x (exceptions F) -> (mx F x<=8)%nat) /\
  5760+108*mass (overlaps F)<=414*tally (Energy.deg F) (exceptions F)-3360*mass (exceptions F)).
Theorem five_reduction : mean42_at69 <-> forall F, ~five_frontier F.
Proof.
 rewrite reduction. split.
 - intros N F [H _];exact (N F H).
 - intros N F H. apply (N F). split;auto. intro B.
   destruct H as [(U&L&_) (_&_&_&_&W)]. destruct (W B) as [S _].
   split;[apply at_least_five;auto|]. split.
   + intros x I. apply split_peak;auto. apply exceptional_points in I;tauto.
   + pose proof (compatibility _ U B). assert (mass F=69) by (unfold mass;rewrite L;auto). lia.
Qed.
Corollary no_four F : Regular 4 F -> length F=69%nat ->
 in_band F -> mass (points F)=18 -> mass (exceptions F)=4 -> False.
Proof. intros U L B S E. pose proof (at_least_five _ U L B S). lia. Qed.
Corollary conditional_five68 : IotaAtMost 4 27 -> (forall F,~five_frontier F) -> GAtMost 4 68.
Proof. intros I H. apply conditional68_via_mean;[exact I|apply five_reduction,H]. Qed.
Check exterior_compatibility. Print Assumptions exterior_compatibility.
Check at_least_five. Print Assumptions at_least_five.
Check no_four. Print Assumptions no_four.
Check mean_with_four. Print Assumptions mean_with_four.
Check five_reduction. Print Assumptions five_reduction.
Check conditional_five68. Print Assumptions conditional_five68.
