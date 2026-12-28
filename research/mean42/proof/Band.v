Require Export Gluing.
Import ListNotations. Local Open Scope Z_scope.
Definition in_band F := forall x, In x (points F) -> 13<=deg F x<=16.
Lemma chord F x : Regular 4 F -> In x (points F) ->
 13<=deg F x<=16 -> 3*value F x<=1087*deg F x-7540.
Proof.
 intros U I D. pose proof (value_bound _ _ U I) as V. unfold deg,mass in *.
 assert (E:length (starF x F)=13%nat \/ length (starF x F)=14%nat \/
    length (starF x F)=15%nat \/ length (starF x F)=16%nat) by lia.
 destruct E as [E|[E|[E|E]]]; rewrite E in V |- *;cbn [ceiling] in V;lia.
Qed.
Theorem band_bound F : Regular 4 F -> length F=69%nat ->
 in_band F -> 19<=mass (points F) -> total_meetings F<=2895.
Proof.
 intros U L B S.
 assert (C:forall X,incl X (points F) -> 3*tally (value F) X<=1087*tally (deg F) X-7540*mass X).
 { induction X as [|x X IH];intro J;[reflexivity|].
   specialize (IH (fun a I=>J a (or_intror I))). specialize (J x (in_eq _ _)).
   pose proof (chord _ _ U J (B _ J)). cbn [tally]. unfold mass in *. cbn [length];lia. }
 specialize (C _ (incl_refl _)). rewrite (incidence_budget 4 _ U) in C.
 pose proof (total_value _ U). unfold mass in *. rewrite L in *. lia.
Qed.
Definition frequent F := forall x, In x (points F) ->
 3*(deg F x-14)<=frequency F x.
Lemma force_support F : Regular 4 F -> length F=69%nat ->
 (forall R, In R F -> coherent F R) -> frequent F -> 19<=mass (points F).
Proof.
 intros U L A E. pose proof (matching_cut F U A) as G.
 assert (K:forall X, incl X (points F) ->
  3*(tally (deg F) X-14*mass X)<=tally (frequency F) X).
 { induction X as [|x X IH];intros J;[reflexivity|].
   specialize (IH (fun a I=>J a (or_intror I))). specialize (E x (J x (in_eq _ _))).
   cbn [tally]. unfold mass in *. cbn [length];lia. }
 specialize (K _ (incl_refl _)). rewrite (incidence_budget _ _ U) in K.
 unfold mass in *. rewrite L in *. lia.
Qed.
Theorem matching_band F : Regular 4 F -> length F=69%nat -> in_band F ->
 (forall R, In R F -> coherent F R) -> frequent F -> total_meetings F<=2895.
Proof. intros U L B A E. apply band_bound;auto. apply force_support;auto. Qed.
Theorem band_obstruction F : Regular 4 F -> length F=69%nat -> in_band F ->
 42*mass F<total_meetings F -> mass (points F)=18 /\
 ~ ((forall R, In R F -> coherent F R) /\ frequent F).
Proof.
 intros U L B M. pose proof (band_bound _ U L B) as H.
 assert (Q:capped F 16) by (intros x I;apply (proj2 (B _ I))).
 pose proof (sum_below _ _ _ Q) as Y. rewrite (incidence_budget _ _ U) in Y.
 assert (C:mass F=69) by (unfold mass;rewrite L;auto).
 split;[lia|]. intros [A E]. pose proof (force_support _ U L A E). lia.
Qed.
Check band_bound. Print Assumptions band_bound.
Check matching_band. Print Assumptions matching_band.
Check band_obstruction. Print Assumptions band_obstruction.
