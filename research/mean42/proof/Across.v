(** Count the same incidences by common row and by link. *)
Require Export Final SplitLinks PairRows.
Import ListNotations. Local Open Scope Z_scope.
Definition exceptions F := filter (fun x=>negb (splitb F x)) (points F).
Definition overlaps F := filter (double_hit (splitb F)) F.
Lemma valid_split F : valid_flags F (splitb F).
Proof. intros R x I J T. exact (proj1 (split_spec _ _) T _ (link_in _ _ _ I J)). Qed.
Lemma row_total F : Regular 4 F -> in_band F ->
 tally (account F) (points F)<= -108 * mass (overlaps F).
Proof.
 intros U B. set (w:=fun x R=>if memb x R then Ledger.fee F (splitb F) R x else 0).
 assert (A:tally (account F) (points F)=tally (fun x=>tally (w x) F) (points F)).
 { apply sum_same. intros x J. unfold account,starF,w.
   assert (T:forall L, tally (fun R=>Ledger.fee F (splitb F) R x) (filter (memb x) L)=tally (w x) L).
   { induction L as [|R L IH];[reflexivity|]. cbn [filter tally]. unfold w in *.
     destruct (memb x R);cbn [tally];lia. }
   apply T. }
 rewrite A,tally_exchange. unfold overlaps. rewrite <-sum_mark. apply sum_lte.
 intros R I. unfold w. rewrite (incidence_tally 4 F R (Ledger.fee F (splitb F) R)) by auto.
 apply joint_row;auto using valid_split.
Qed.
Theorem compatibility F : Regular 4 F -> in_band F ->
 240*(4*mass F-14*mass (points F))+108*mass (overlaps F)
 <=414*tally (Energy.deg F) (exceptions F)-3360*mass (exceptions F).
Proof.
 intros U B.
 assert (L:forall X,incl X (points F) ->
  let Y:=filter (fun x=>negb (splitb F x)) X in
  240*(tally (Energy.deg F) X-14*mass X)
  <=tally (account F) X + 414*tally (Energy.deg F) Y-3360*mass Y).
 { induction X as [|x X IH];intro J;[reflexivity|].
   specialize (IH (fun a I=>J _ (or_intror I))). specialize (J _ (in_eq _ _)).
   cbv zeta in *. cbn [tally filter]. destruct (splitb F x) eqn:E;cbn [negb tally].
   - pose proof (account_split _ _ U J E). unfold mass in *. cbn [length]. lia.
   - rewrite (account_exception _ _ E). unfold mass in *. cbn [length]. lia. }
 specialize (L _ (incl_refl _)). cbv zeta in L. fold (exceptions F) in L.
 rewrite (incidence_budget _ _ U) in L. pose proof (row_total _ U B). lia.
Qed.
Lemma exceptional_points F x : In x (exceptions F) <-> In x (points F) /\ splitb F x=false.
Proof. unfold exceptions. rewrite filter_In,negb_true_iff;tauto. Qed.
Lemma overlap_pair F x y : Regular 4 F -> In x (exceptions F) -> In y (exceptions F) ->
 x<>y -> mass (starF y (starF x F))<=mass (overlaps F).
Proof.
 intros U I J D. apply exceptional_points in I as [_ X]. apply exceptional_points in J as [_ Y].
 unfold mass. apply Nat2Z.inj_le,NoDup_incl_length.
 - apply NoDup_filter,NoDup_filter,SetNoDup_NoDup,U.
 - intros R V. apply filter_In in V as [V C]. apply filter_In in V as [V A].
   apply memb_true_iff in A,C. apply filter_In. split;auto. unfold double_hit. apply Nat.leb_le.
   pose proof (Permutation_length (part_perm (splitb F) R)) as L. rewrite app_length in L.
   rewrite (proj1 (member_size _ _ U _ V)) in L.
   assert (G:incl [x;y] (filter (fun z=>negb (splitb F z)) R)).
   { intros z [<-|[<-|[]]];apply filter_In;[rewrite X|rewrite Y];auto. }
   pose proof (NoDup_incl_length (ltac:(repeat constructor;simpl;intuition congruence):NoDup [x;y]) G).
   cbn [length] in *. lia.
Qed.
Definition strict18 F :=
 2<=mass (exceptions F) /\
 (forall x,In x (exceptions F) -> (mx F x<=8)%nat) /\
 (mass (exceptions F)=2 ->
  31<=tally (Energy.deg F) (exceptions F) /\
  (tally (Energy.deg F) (exceptions F)=31 -> mass (overlaps F)<=3)).
Theorem necessary18 F : Regular 4 F -> length F=69%nat ->
 in_band F -> mass (points F)=18 -> strict18 F.
Proof.
 intros U L B H. pose proof (compatibility _ U B) as C.
 assert (D:mass F=69) by (unfold mass;rewrite L;auto).
 assert (T:tally (Energy.deg F) (exceptions F)<=mass (exceptions F)*16).
 { apply sum_below. intros x J. apply exceptional_points in J. apply B,J. }
 assert (N:0<=mass (overlaps F)) by (unfold mass;lia).
 split;[lia|]. split;[intros x J;apply split_peak;auto;apply exceptional_points in J;tauto|lia].
Qed.
Corollary two_links F x y : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (points F)=18 -> exceptions F=[x;y] ->
 31<=Energy.deg F x+Energy.deg F y /\
 (Energy.deg F x+Energy.deg F y=31 -> mass (starF y (starF x F))<=3).
Proof.
 intros U L B S E. destruct (necessary18 _ U L B S) as (_&_&H).
 assert (N:NoDup (exceptions F)) by (apply NoDup_filter,points_NoDup).
 rewrite E in H,N. specialize (H eq_refl). cbn [tally] in H.
 split;[lia|]. intro V. transitivity (mass (overlaps F));[|lia].
 apply overlap_pair;auto;[rewrite E;simpl;auto|rewrite E;simpl;auto|].
 inversion N;subst. intro G;subst;auto using in_eq.
Qed.
Theorem band_mean F : Regular 4 F -> length F=69%nat -> in_band F ->
 ~strict18 F -> total_meetings F<=42*mass F.
Proof.
 intros U L B H. destruct (Z_le_gt_dec (total_meetings F) (42*mass F));auto.
 exfalso. apply H,necessary18;auto. apply band_obstruction;auto;lia.
Qed.
Definition pair_frontier F := frontier69 F /\ (in_band F -> strict18 F).
Theorem pair_reduction : mean42_at69 <-> forall F, ~pair_frontier F.
Proof.
 rewrite reduction. split.
 - intros N F [H _];exact (N F H).
 - intros N F H. apply (N F). split;auto. intros B.
   destruct H as [(U&L&_) (_&_&_&_&W)]. apply necessary18;auto. apply W,B.
Qed.
From Sunflower Require Import IotaRate.
Theorem conditional_pair68 : IotaAtMost 4 27 -> (forall F,~pair_frontier F) -> GAtMost 4 68.
Proof. intros I H. apply conditional68_via_mean;[exact I|apply pair_reduction,H]. Qed.
Print Assumptions compatibility.
Print Assumptions necessary18.
Print Assumptions two_links.
Print Assumptions band_mean.
Print Assumptions pair_reduction.
Print Assumptions conditional_pair68.
