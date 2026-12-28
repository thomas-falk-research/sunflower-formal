(** This interface isolates the unproved combinatorial transfer.
    No axiom asserting its realization is introduced. *)
From Coq Require Import Arith List Lia NArith ZArith Bool.
From Sunflower Require Import Sunflower Stability4 LinkCombine IotaRate.
Require Import WeightedRoot Profiles.
Import ListNotations.
Local Open Scope nat_scope.
(* m is the maximum singleton count among roots through this point,
   s is its current singleton count, k is the rest of the link. *)
Record Point (marked exception:bool) (k s m:nat) : Prop := {
  maximum : s <= m;
  flag : marked = ((9 <=? m) || (8 <=? s));
  free_eight : m=8 -> s+k <= m+8;
  budget_seven : m=7 -> 7*(s+k-7-7) <= 20;
  blocked : exception=true -> marked=false -> s<=3
}.
Definition contribution s m k : Z := if 9 <=? m then (Z.of_nat s - Z.of_nat k)%Z else 0%Z.
Lemma point_cap f e k s m :
 Point f e k s m ->
 (Z.of_nat s <= Z.of_nat (bound f e k) + contribution s m k)%Z.
Proof.
 intros [H F H8 H7 Ex]. unfold contribution,bound.
 destruct (9 <=? m) eqn:Em.
 - simpl in F. subst f. pose proof (Nat.le_max_r 8 k). lia.
 - apply Nat.leb_gt in Em. change (f = (8 <=? s)) in F.
   destruct (8 <=? s) eqn:Es.
   + apply Nat.leb_le in Es. subst f. pose proof (Nat.le_max_l 8 k). lia.
   + apply Nat.leb_gt in Es. subst f. destruct e.
     * specialize (Ex eq_refl eq_refl). lia.
     * destruct (k <=? 9) eqn:Ek; [lia|apply Nat.leb_gt in Ek;lia].
Qed.
Definition encoding (F:Family) (G:list weight) R :=
 exists z m p sa sb sc sd ma mb mc md,
 compatible z m p /\
 Point (0 <? m) (special z m p) (ka z p) sa ma /\
 Point (1 <? m) (special z m p) (kb z p) sb mb /\
 Point (2 <? m) (special z m p) (kc z p) sc mc /\
 Point (3 <? m) (special z m p) (kd z p) sd md /\
 length (Meeting R F) = 1 + pairs p + tr z + sa + sb + sc + sd /\
 gain G R = (contribution sa ma (ka z p) + contribution sb mb (kb z p) +
             contribution sc mc (kc z p) + contribution sd md (kd z p))%Z.
Definition Realizes F :=
 exists G, Forall (Split F) G /\ forall R, In R F -> encoding F G R.
Lemma realizes_cover F : Realizes F -> ProfileCover F.
Proof.
 intros (G&HS&H). exists G. split;[assumption|].
 intros R HR. destruct (H R HR) as
 (z&m&p&sa&sb&sc&sd&ma&mb&mc&md&K&A&B&C&D&E&L).
 apply score_bound in K. unfold score in K. cbv zeta in K.
 apply point_cap in A. apply point_cap in B. apply point_cap in C. apply point_cap in D.
 unfold mass. lia.
Qed.
Open Scope Z_scope.
Lemma sum_local (F L:Family) G :
 (forall R, In R L -> mass (Meeting R F) <= 48 + gain G R) ->
 tally (fun R=>mass (Meeting R F)) L <= 48 * mass L + tally (gain G) L.
Proof.
 induction L as [|x L IH]; intro H;[reflexivity|].
 specialize (IH (fun R I=>H R (or_intror I))).
 specialize (H x (or_introl eq_refl)).
 change (mass (Meeting x F)+ tally (fun R=>mass (Meeting R F)) L <=
    48*Z.of_nat (S (length L)) + (gain G x + tally (gain G) L)).
 rewrite Nat2Z.inj_succ. unfold mass in *. lia.
Qed.
Theorem weighted_mean F : Realizes F ->
 tally (fun R=>mass (Meeting R F)) F <= 48 * mass F.
Proof.
 intro H. apply realizes_cover in H. destruct H as (G&HS&Hall).
 pose proof (sum_local F F G Hall). pose proof (gain_nonpositive F G HS). lia.
Qed.
Definition Transfer := forall F, Uniform 4 F -> Distinct F ->
  ~ContainsKSunflower 3 F -> Realizes F.
Theorem bridge : Transfer -> CoversFour.
Proof. intros H F U D N. apply realizes_cover, H;assumption. Qed.
Theorem via_descent : Transfer -> LinkDescent 4 21 54 -> GAtMost 4 68.
Proof. intro H. apply conditional_68, bridge, H. Qed.
Print Assumptions weighted_mean.
Print Assumptions via_descent.
