Require Export Heavy.
Import ListNotations. Local Open Scope Z_scope.
Definition extra F := tally (Energy.deg F) (above18 F) - 19*mass (above18 F).
Lemma extreme_bound F : Regular 4 F ->
 let a:=mass (above18 F) in let b:=extra F in
 0<=b<=a /\ tally (value F) (above18 F)<=4631*a+509*b /\ (capped F 19 -> b=0).
Proof.
 intros U. unfold extra.
 assert (W:forall X,incl X (above18 F) ->
   let a:=mass X in let b:=tally (Energy.deg F) X-19*a in
   0<=b<=a /\ tally (value F) X<=4631*a+509*b /\ (capped F 19 -> b=0)).
 { induction X as [|x X IH];intro J;[unfold mass;cbn;lia|].
   specialize (IH (fun z G=>J _ (or_intror G))). specialize (J _ (in_eq _ _)).
   apply filter_In in J as [I A]. unfold heavy in A. apply Nat.leb_le in A.
   pose proof (value_bound _ _ U I) as V. pose proof (all_degrees _ U x I) as D.
   assert (E:Energy.deg F x=19 \/ Energy.deg F x=20) by (unfold Energy.deg,mass in *;lia).
   assert (P:value F x<=4631+509*(Energy.deg F x-19)).
   { unfold Energy.deg,mass in *. destruct E as [E|E];
     [replace (length (starF x F)) with 19%nat in V by lia|
      replace (length (starF x F)) with 20%nat in V by lia];cbn [ceiling] in V;lia. }
   assert (Y:mass (x::X)=1+mass X) by (unfold mass;cbn [length];lia).
   cbv zeta in *. cbn [tally]. split;[lia|]. split;[lia|]. intro C.
   specialize (proj2 (proj2 IH) C) as B. specialize (C x I). lia. }
 apply W,incl_refl.
Qed.
Definition pass_entry a b :=
 let A:=Z.of_nat a in let B:=Z.of_nat b in
 if (B<=?A) && (19*A+B<=?138) then
  let test:=fun k=>col excess18 (Z.to_nat (k-18*A-B))+1380+4536*A+504*B <? 52320 in
  test 203 && (negb (B=?0) || test 208)
 else true.
Lemma entries : forallb (fun a=>forallb (pass_entry a) (seq 0 8)) (seq 0 8)=true.
Proof. exact (eq_refl true <: forallb (fun a=>forallb (pass_entry a) (seq 0 8)) (seq 0 8)=true). Qed.
Lemma lookup_bound a b : 0<=a<=7 -> 0<=b<=a -> 19*a+b<=138 ->
 let test:=fun k=>col excess18 (Z.to_nat (k-18*a-b))+1380+4536*a+504*b <52320 in
 test 203 /\ (b=0 -> test 208).
Proof.
 intros A B D. pose proof entries as P. rewrite forallb_forall in P.
 specialize (P (Z.to_nat a) ltac:(apply in_seq;lia)). rewrite forallb_forall in P.
 specialize (P (Z.to_nat b) ltac:(apply in_seq;lia)). unfold pass_entry in P.
 rewrite !Z2Nat.id in P by lia. rewrite (proj2 (Z.leb_le b a) ltac:(lia)),(proj2 (Z.leb_le _ _ ) D) in P.
 cbn [andb] in P. apply andb_true_iff in P as [X Y]. split;[apply Z.ltb_lt,X|].
 intro E. apply orb_true_iff in Y as [Y|Y];[rewrite E in Y;discriminate|apply Z.ltb_lt,Y].
Qed.
Lemma low_pack F n : Regular 4 F -> (n<=215)%nat ->
 tally (Energy.deg F) (rest18 F)-mass (rest18 F)<=Z.of_nat n ->
 tally (value F) (rest18 F)-5*tally (Energy.deg F) (rest18 F)<=col excess18 n.
Proof.
 intros U N D. pose proof excess18_valid as P. apply andb_true_iff in P as [_ P].
 rewrite forallb_forall in P.
 assert (Q:incl (rest18 F) (points F)) by (intros x J;apply filter_In in J;tauto).
 assert (G:forall X,incl X (rest18 F) -> forall m,(m<=215)%nat ->
   tally (Energy.deg F) X-mass X<=Z.of_nat m ->
   tally (value F) X-5*tally (Energy.deg F) X<=col excess18 m).
 { induction X as [|x X IH];intros J m K H.
   - specialize (P m ltac:(apply in_seq;lia)). apply andb_true_iff in P as [P _].
     apply Z.leb_le in P. cbn [tally];lia.
   - assert (JX:incl X (rest18 F)) by (intros a I;apply J;right;auto).
     assert (T:mass X<=tally (Energy.deg F) X).
     { clear IH H J. induction X as [|a V IV];[reflexivity|].
       specialize (IV (fun y I=>JX y (or_intror I))).
       pose proof (positive_degree F a (Q _ (JX _ (in_eq _ _)))).
       unfold Energy.deg,mass in *. cbn [tally length];lia. }
     specialize (J x (in_eq _ _)). apply filter_In in J as [I E].
     apply negb_true_iff in E. apply Nat.leb_gt in E.
     pose proof (positive_degree _ _ I). pose proof (value_bound _ _ U I).
     set (d:=length (starF x F)) in *.
     assert (W:Energy.deg F x=Z.of_nat d) by reflexivity.
     assert (Z:mass (x::X)=1+mass X) by (unfold mass;cbn [length];lia).
     cbn [tally] in H. specialize (IH JX (m-(d-1))%nat ltac:(lia) ltac:(lia)).
     specialize (P m ltac:(apply in_seq;lia)). apply andb_true_iff in P as [_ P].
     rewrite forallb_forall in P. specialize (P d ltac:(apply in_seq;lia)).
     apply orb_true_iff in P as [P|P];[apply Nat.ltb_lt in P;lia|apply Z.leb_le in P].
     cbn [tally]. lia. }
 apply G;auto;apply incl_refl.
Qed.
Theorem support_refined F : Regular 4 F -> length F=69%nat -> 2899<=total_meetings F ->
 mass (points F)<=72 /\ (capped F 19 -> mass (points F)<=67).
Proof.
 intros U L M. pose proof (extreme_bound _ U) as X. cbv zeta in X.
 destruct X as [B [V W]].
 pose proof (at_most_seven _ U L).
 pose proof (heavy_budget _ U). pose proof (total_value _ U) as Y.
 assert (J:mass F=69) by (unfold mass;rewrite L;auto).
 assert (T:0<=mass (above18 F)) by (unfold mass;lia).
 set (a:=mass (above18 F)) in *.
 assert (E:tally (Energy.deg F) (above18 F)=19*a+extra F) by (unfold extra,a;lia).
 pose proof (lookup_bound a (extra F) ltac:(lia) B ltac:(lia)) as G. cbv zeta in G.
 pose proof (part_perm (heavy F) (points F)) as P.
 change (Permutation (points F) (above18 F++rest18 F)) in P.
 pose proof (incidence_budget _ _ U) as D. rewrite (tsum_perm _ _ _ P),tsum_app in D. rewrite (tsum_perm _ _ _ P),tsum_app in Y.
 assert (Z:mass (points F)=a+mass (rest18 F)).
 { unfold a,mass. rewrite (Permutation_length P),app_length;lia. }
 assert (K:forall k,203<=k<=208 ->
  col excess18 (Z.to_nat (k-18*a-extra F))+1380+4536*a+504*extra F <52320 ->
  mass (points F)<276-k).
 { intros k R Q. destruct (Z_lt_ge_dec (mass (points F)) (276-k));auto.
   pose proof (low_pack F (Z.to_nat (k-18*a-extra F)) U ltac:(lia) ltac:(lia)). lia. }
 split.
 - specialize (K 203 ltac:(lia) (proj1 G));lia.
 - intro C. specialize (K 208 ltac:(lia) (proj2 G (W C)));lia.
Qed.
Print Assumptions extreme_bound.
Check support_refined. Print Assumptions support_refined.
Lemma minimum_support F : Regular 4 F -> length F=69%nat -> 15<=mass (points F).
Proof.
 intros U L. pose proof (at_most_seven _ U L).
 pose proof (incidence_budget _ _ U) as H1.
 assert (G:forall X,incl X (points F) ->
   tally (Energy.deg F) X<=18*mass X+2*mass (filter (heavy F) X)).
 { induction X as [|x X IH];intro J;[reflexivity|].
   specialize (IH (fun a I=>J a (or_intror I))). specialize (J _ (in_eq _ _)).
   pose proof (all_degrees _ U x J). unfold Energy.deg,mass in *.
   cbn [tally filter]. destruct (heavy F x) eqn:E;cbn [length].
   - lia.
   - unfold heavy in E;apply Nat.leb_gt in E;lia. }
 specialize (G _ (incl_refl _)). fold (above18 F) in G.
 assert (M:mass F=69) by (unfold mass;rewrite L;auto). lia.
Qed.
Definition frontier69 F := residual F /\
 15<=mass (points F)<=72 /\ (capped F 19 -> mass (points F)<=67) /\
 mass (above18 F)<=7 /\ tally (Energy.deg F) (above18 F)<=138 /\
 (in_band F -> mass (points F)=18 /\ ~ ((forall R,In R F -> coherent F R) /\ frequent F)).
Theorem reduction : mean42_at69 <-> forall F, ~frontier69 F.
Proof.
 split.
 - intros M F [X _]. exact (proj1 exact_reduction M F X).
 - intros N F U L. destruct (Z_le_gt_dec (total_meetings F) (42*mass F));[auto|].
   exfalso. apply (N F).
   pose proof (remaining_cases F U L ltac:(lia)) as G.
   assert (D:2899<=total_meetings F) by (destruct G as (_&_&_&_&_&_&_&_&_&E);lia).
   destruct (support_refined _ U L D) as (A&B).
   split;[exact G|]. split;[split;[apply minimum_support;auto|auto]|].
   split;[auto|]. split;[apply at_most_seven;auto|]. split.
   + pose proof (heavy_budget _ U). assert (J:mass F=69) by (unfold mass;rewrite L;auto). lia.
   + intro H. apply band_obstruction;auto;lia.
Qed.
From Sunflower Require Import IotaRate.
Corollary conditional68 : IotaAtMost 4 27 -> (forall F,~frontier69 F) -> GAtMost 4 68.
Proof. intros I H. apply conditional68_via_mean;[exact I|apply reduction;auto]. Qed.
Print frontier69.
Check minimum_support. Print Assumptions minimum_support.
Check reduction. Print Assumptions reduction.
Check conditional68. Print Assumptions conditional68.
