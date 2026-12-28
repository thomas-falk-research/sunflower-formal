Require Export Rebate.
Import ListNotations. Local Open Scope Z_scope.
Definition capped F b := forall x, In x (points F) -> deg F x <= b.
Definition high_count F := tally (fun x=>if 7<=?deg F x then 1 else 0) (points F).
Lemma bands d v : 0<=d<=15 -> d<>6 ->
  v<=13*d*d -> (d=15 -> v<=2883) ->
  let h:=if 7<=?d then 1 else 0 in
  v<=65*d + (2883-65*15)*h /\ v<=280*d + (2883-280*15)*h.
Proof.
 intros D E U V. destruct (Z.eq_dec d 15) as [A|A].
 - specialize (V A). subst d;cbn;lia.
 - destruct (Z.leb_spec 7 d);cbv zeta;split;nia.
Qed.
Lemma without_six F : Regular 4 F -> capped F 15 ->
 (forall x,In x (points F) -> deg F x<>6) -> length F=69%nat ->
 tally (value F) (points F)<=52284.
Proof.
 intros U C E L.
 assert (P:forall X, incl X (points F) ->
  let d:=tally (deg F) X in let h:=tally (fun x=>if 7<=?deg F x then 1 else 0) X in
  tally (value F) X<=65*d+(2883-65*15)*h /\ tally (value F) X<=280*d+(2883-280*15)*h).
 { induction X as [|x X IH];intro J;[split;reflexivity|].
   specialize (IH (fun a I=>J a (or_intror I))). specialize (J x (in_eq _ _)).
   pose proof (bands _ _ (conj (ltac:(unfold deg,mass;lia):0<=deg F x) (C _ J))
    (E _ J) (value_sq _ x U) (value15_plain _ x U)).
   cbv zeta in *. cbn [tally]. lia. }
 specialize (P _ (incl_refl _)). rewrite (incidence_budget 4 _ U) in P.
 unfold mass in P. rewrite L in P. cbv zeta in P. lia.
Qed.
Definition adjusted F y x := value F x + toll (deg (Lx x F) y).
Lemma affine F y x : Regular 4 F -> deg F x<=15 ->
  15*adjusted F y x <= 2883*deg F x.
Proof.
 intros U D. unfold adjusted. destruct (Z.eq_dec (deg F x) 15).
 - pose proof (value15 _ _ y U e). lia.
 - pose proof (value_sq F x U). pose proof (toll_ub (deg (Lx x F) y)).
   assert (Nonneg:0<=deg F x) by (unfold deg,mass;lia).
   destruct (Z.eq_dec (deg F x) 0) as [E|E];[|nia].
   assert (J:deg (Lx x F) y=0).
   { unfold deg,mass in E |- *. rewrite Lx_eq. destruct (starF x F) as [|A L];[reflexivity|cbn in E;lia]. }
   rewrite J. unfold toll. nia.
Qed.
Lemma with_six F y : Regular 4 F -> capped F 15 ->
 In y (points F) -> deg F y=6 -> length F=69%nat ->
 tally (value F) (points F)<=52284.
Proof.
 intros U C I D L.
 destruct (in_split _ _ I) as (A&B&E).
 assert (P:Permutation (points F) (y::(A++B))) by
   (rewrite E;apply Permutation_sym,Permutation_middle).
 pose proof (incidence_budget _ _ U) as Q. rewrite (tsum_perm _ _ _ P) in Q.
 cbn [tally] in Q. unfold mass in Q. rewrite L,D in Q.
 assert (G:forall X,incl X (points F) -> 15*tally (adjusted F y) X<=2883*tally (deg F) X).
 { induction X as [|x X IH];intro J;[reflexivity|].
   specialize (IH (fun a T=>J a (or_intror T))).
   pose proof (affine F y x U (C _ (J x (in_eq _ _)))). cbn [tally];lia. }
 specialize (G (A++B) ltac:(intros x J;rewrite E;apply in_app_iff;apply in_app_iff in J;simpl;tauto)).
 pose proof (rebate_ceiling _ (Lx_reg y F U)) as R.
 assert (W:mass (Lx y F)=6) by (unfold mass;rewrite Lx_eq,map_length;exact D).
 rewrite W,<- (sum_toll F y),(tsum_perm _ _ _ P) in R.
 assert (Y:deg (Lx y F) y=0).
 { unfold deg,mass. rewrite Lx_eq,through_map,Nat.eqb_refl. reflexivity. }
 cbn [tally] in R. rewrite Y in R. change (toll 0) with 0 in R. fold (value F y) in R.
 unfold adjusted in G. rewrite add_tally in G.
 rewrite (tsum_perm _ _ _ P). cbn [tally]. lia.
Qed.
Theorem bounded_total F : Regular 4 F -> length F=69%nat -> capped F 15 ->
 total_meetings F<=2897.
Proof.
 intros U L C. pose proof (total_value _ U) as B. unfold mass in B. rewrite L in B.
 assert (K:tally (value F) (points F)<=52284).
 { destruct (existsb (fun x=>deg F x =? 6) (points F)) eqn:E.
   - apply existsb_exists in E as (y&I&D). apply Z.eqb_eq in D. exact (with_six F y U C I D L).
   - apply without_six;auto. intros x I D. apply Bool.not_true_iff_false in E. apply E.
     apply existsb_exists. exists x;split;[auto|apply Z.eqb_eq,D]. }
 lia.
Qed.
Theorem mean42_bounded F : Regular 4 F -> length F=69%nat -> capped F 15 ->
 total_meetings F <= 42*mass F.
Proof. intros U L C. pose proof (bounded_total _ U L C). unfold mass;rewrite L;lia. Qed.
Theorem necessary_high F : Regular 4 F -> length F=69%nat ->
 42*mass F < total_meetings F -> exists x,In x (points F) /\ 16<=deg F x.
Proof.
 intros U L H. destruct (existsb (fun x=>16<=? deg F x) (points F)) eqn:E.
 - apply existsb_exists in E as (x&I&D). exists x;split;[auto|apply Z.leb_le,D].
 - exfalso. refine (Z.lt_irrefl _ (Z.lt_le_trans _ _ _ H (mean42_bounded F U L _))).
   intros x I. destruct (Z_le_gt_dec (deg F x) 15);auto. exfalso.
   apply Bool.not_true_iff_false in E. apply E,existsb_exists. exists x;split;[auto|apply Z.leb_le;lia].
Qed.
Check bounded_total. Print Assumptions bounded_total.
Check mean42_bounded. Print Assumptions mean42_bounded.
Check necessary_high. Print Assumptions necessary_high.
