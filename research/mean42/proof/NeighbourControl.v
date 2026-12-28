(** Local control for the second integer profile. Each incident four-set
    contributes three neighbours, hence the sum of positive codegrees is 48. *)
Require Export Rebate.
Import ListNotations. Local Open Scope Z_scope.
Definition five_or_six F x :=
 forall y,In y (points (Lx x F)) ->
   deg (Lx x F) y=5 \/ deg (Lx x F) y=6.
Definition six_neighbours F x :=
 mass (filter (fun y=>deg (Lx x F) y=?6) (points (Lx x F))).
Theorem three_sixes F x : Regular 4 F -> deg F x=16 -> five_or_six F x ->
 3<=six_neighbours F x.
Proof.
 intros U D H. pose proof (incidence_budget _ _ (Lx_reg x F U)) as Q.
 assert (M:mass (Lx x F)=16) by (unfold mass;rewrite Lx_eq,map_length;exact D).
 rewrite M in Q. set (L:=Lx x F) in *. unfold five_or_six in H. fold L in H.
 assert (G:forall X,incl X (points L) ->
  tally (deg L) X=5*mass X+mass (filter (fun y=>deg L y=?6) X)).
 { induction X as [|y X IH];intro J;[reflexivity|].
   specialize (IH (fun a I=>J _ (or_intror I))). specialize (H _ (J _ (in_eq _ _))).
   cbn [filter tally]. destruct (Z.eqb_spec (deg L y) 6);unfold mass in *;cbn [length];lia. }
 rewrite (G _ (incl_refl _)) in Q. unfold six_neighbours. fold L.
 assert (0<=mass (filter (fun y=>deg L y=?6) (points L))) by (unfold mass;lia).
 lia.
Qed.
Corollary two_directed_impossible F X : Regular 4 F -> mass X=4 ->
 (forall x,In x X -> deg F x=16 /\ five_or_six F x) ->
 tally (six_neighbours F) X<>2.
Proof.
 intros U M H.
 assert (G:forall L,incl L X -> 3*mass L<=tally (six_neighbours F) L).
 { induction L as [|a L IH];intro J;[reflexivity|].
   specialize (IH (fun b I=>J _ (or_intror I))). destruct (H _ (J a (in_eq _ _))) as [D P].
   pose proof (three_sixes _ _ U D P). cbn [tally]. unfold mass in *. cbn [length]. lia. }
 specialize (G _ (incl_refl _)). lia.
Qed.
Print Assumptions three_sixes.
Print Assumptions two_directed_impossible.
