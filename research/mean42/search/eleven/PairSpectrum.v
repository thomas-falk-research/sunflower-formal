(** Intersection-only tests on J(18,4). The five arguments are six times
    the binomial moments of an ordered intersection distribution. *)
Require Import Identities Bounds Band.
Import ListNotations. Local Open Scope Z_scope.

Lemma linear_tally {A} (f g:A->Z) (D:list A) lo hi :
 (forall x, In x D -> lo*f x<=g x<=hi*f x) ->
 lo*tally f D<=tally g D<=hi*tally f D.
Proof.
 induction D as [|x D IH];intro H;[cbn [tally];lia|].
 specialize (IH (fun y I=>H _ (or_intror I))). specialize (H _ (in_eq _ _)).
 cbn [tally]. rewrite !Z.mul_add_distr_l;lia.
Qed.

Lemma triple_moment F : Regular 4 F -> 24*mass F<=R2 F<=48*mass F.
Proof.
 intro U.
 assert (T:forall x y, 2*qxy F x y<=square_sum (completions F x y)<=4*qxy F x y).
 { intros x y. pose proof (triple_budget _ x y U) as H.
   pose proof (linear_tally (rxyz F x y) (fun z=>rxyz F x y z*rxyz F x y z)
     (points (completions F x y)) 1 2) as P.
   rewrite H in P. assert (A:forall z, In z (points (completions F x y)) ->
     1*rxyz F x y z<=rxyz F x y z*rxyz F x y z<=2*rxyz F x y z).
   { intros z J. pose proof (proj2 (multiplicity_caps F x y z U)).
     unfold rxyz,Energy.deg,mass in *;nia. }
   specialize (P A). unfold square_sum. unfold rxyz in P;lia. }
 assert (B:forall x, 6*Energy.deg F x<=Q2 (Lx x F)<=12*Energy.deg F x).
 { intro x. pose proof (linear_tally (qxy F x) (fun y=>square_sum (completions F x y))
     (points (Lx x F)) 2 4 (fun y _=>T x y)) as P.
   rewrite (pair_budget _ _ U) in P. unfold Q2. unfold completions in P;lia. }
 pose proof (linear_tally (Energy.deg F) (fun x=>Q2 (Lx x F))
   (points F) 6 12 (fun x _=>B x)) as P.
 rewrite (incidence_budget _ _ U) in P. unfold R2. lia.
Qed.

Lemma degree_moment F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (points F)=18 -> 4236<=square_sum F<=4260.
Proof.
 intros G L B S.
 assert (V:mass F=69) by (unfold mass;rewrite L;auto).
 assert (P:forall X,incl X (points F) ->
   31*tally (Energy.deg F) X-240*mass X <= tally (fun x=>Energy.deg F x*Energy.deg F x) X
   <=29*tally (Energy.deg F) X-208*mass X).
 { induction X as [|x X IH];intro I;[cbn;lia|].
   specialize (IH (fun y Y=>I _ (or_intror Y))). specialize (B x (I _ (in_eq _ _))).
   assert (E:mass (x::X)=1+mass X) by (unfold mass;cbn [length];lia).
   cbn [tally]. rewrite E.
   assert (Y:Energy.deg F x=13 \/ Energy.deg F x=14 \/ Energy.deg F x=15 \/ Energy.deg F x=16) by lia.
   destruct Y as [Y|[Y|[Y|Y]]];rewrite Y;lia. }
 specialize (P _ (incl_refl _)). rewrite (incidence_budget _ _ G) in P.
 unfold square_sum. lia.
Qed.

(** Rows of 1113840 times the inverse inclusion eigenvalue matrix. *)
Definition w0 (a:Z) := 364*a.
Definition w1 a b := -1768*a+1989*b.
Definition w2 a b c := 3240*a-6885*b+12240*c.
Definition w3 a b c d := -2652*a+7956*b-26520*c+92820*d.
Definition w4 a b c d e := 816*a-3060*b+14280*c-92820*d+1113840*e.
Definition interior a b c d e := 0<w0 a /\ 0<w1 a b /\ 0<w2 a b c /\
 0<w3 a b c d /\ 0<w4 a b c d e.

Theorem entire_box S M R : 4236<=S<=4260 -> 2899<=M<=3105 -> 1656<=R<=3312 ->
 interior (6*4761) (6*S) (6*S-6*M+R-6*69) R (6*69).
Proof. unfold interior,w0,w1,w2,w3,w4;lia. Qed.

Theorem band_interior F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (points F)=18 -> 2899<=total_meetings F ->
 interior (6*4761) (6*square_sum F) (3*Q2 F) (R2 F) (6*69).
Proof.
 intros U L B P H. pose proof (triple_moment F U) as T.
 pose proof (meeting_identity _ U) as I.
 pose proof (cap16 F U L (fun x J=>proj2 (B x J))) as A.
 assert (Z:mass F=69) by (unfold mass;rewrite L;auto).
 replace (3*Q2 F) with (6*square_sum F-6*total_meetings F+R2 F-6*69) by lia.
 apply entire_box;[apply degree_moment;auto|lia|lia].
Qed.

(** An integer linear combination of the five inclusion kernels with
    nonnegative eigenvalues cannot rule out any vector inside this box. *)
Definition eigen_nonnegative i j k l m :=
 0<=3060*i+2720*j+720*k+60*l+m /\ 0<=560*j+315*k+42*l+m /\
 0<=91*k+26*l+m /\ 0<=12*l+m /\ 0<=m.
Theorem nonnegative_combination a b c d e i j k l m :
 interior a b c d e -> eigen_nonnegative i j k l m ->
 0<=i*a+j*b+k*c+l*d+m*e.
Proof.
 intros (A&B&C&D&E) (I&J&K&L&M).
 assert (P:1113840*(i*a+j*b+k*c+l*d+m*e)=
  (3060*i+2720*j+720*k+60*l+m)*w0 a+(560*j+315*k+42*l+m)*w1 a b+
  (91*k+26*l+m)*w2 a b c+(12*l+m)*w3 a b c d+m*w4 a b c d e).
 { unfold w0,w1,w2,w3,w4. ring. }
 pose proof (Z.mul_nonneg_nonneg _ _ I (Z.lt_le_incl _ _ A)).
 pose proof (Z.mul_nonneg_nonneg _ _ J (Z.lt_le_incl _ _ B)).
 pose proof (Z.mul_nonneg_nonneg _ _ K (Z.lt_le_incl _ _ C)).
 pose proof (Z.mul_nonneg_nonneg _ _ L (Z.lt_le_incl _ _ D)).
 pose proof (Z.mul_nonneg_nonneg _ _ M (Z.lt_le_incl _ _ E)). lia.
Qed.
Print Assumptions entire_box.
Print Assumptions band_interior.
Print Assumptions nonnegative_combination.
