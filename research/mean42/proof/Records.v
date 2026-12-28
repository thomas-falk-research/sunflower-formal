(** Extract the two failed assemblies' incident codegrees directly from
    their row fields. No realization of block slots is assumed. *)
Require Export Identities.
Import ListNotations.
Local Open Scope nat_scope.
Record slot := profile { zz:Labels; pp:Counts; ns:nat }.
Definition records a b :=
 repeat (profile (lab 0 0 0 0) (cnt 0 3 3 3 3 0) 4) 3 ++
 repeat (profile (lab 1 1 2 2) (cnt 1 1 1 1 1 1) 4) 18 ++
 repeat (profile (lab 1 1 1 2) (cnt 1 1 2 1 2 2) 3) 32 ++
 repeat (profile (lab 1 1 0 0) (cnt 0 3 3 3 3 2) 2) a ++
 repeat (profile (lab 1 1 0 0) (cnt 0 3 3 3 3 3) 2) b.
(** A pair sees the row, its exact pair cell and the two possible
    replacements at the other positions. Split points come first. *)
Definition directed (r:slot) :=
 let z:=zz r in let p:=pp r in
 let q:=fun h x y=>1+h+occupied x+occupied y in
 let ab:=q (i p) (zc z) (zd z) in let ac:=q (j p) (zb z) (zd z) in
 let ad:=q (Profiles.k p) (zb z) (zc z) in let bc:=q (l p) (za z) (zd z) in
 let bd:=q (u p) (za z) (zc z) in let cd:=q (v p) (za z) (zb z) in
 concat (skipn (ns r) [[ab;ac;ad];[ab;bc;bd];[ac;bc;cd];[ad;bd;cd]]).
Definition ee6 (r:slot) :=
 if (ns r=?2) && (1+v (pp r)+occupied (za (zz r))+occupied (zb (zz r))=?6)
 then 1%Z else 0%Z.
Definition score_part r :=
 let z:=zz r in let p:=pp r in
 1+Profiles.pairs p+tr z+
 fold_right Nat.add 0 (map (fun k=>16-k) (skipn (ns r) [ka z p;kb z p;kc z p;kd z p])).
Definition mock_M a b :=
 12*2*7*8+2*2*8*8+fold_right Nat.add 0 (map score_part (records a b)).
Example score_check : mock_M 6 10=2899 /\ mock_M 10 6=2903.
Proof. split;vm_compute;reflexivity. Qed.
Local Open Scope Z_scope.
Theorem first_mock F : tally (pair_hits F 6) F<>tally ee6 (records 6 10).
Proof. change (tally (pair_hits F 6) F<>10). apply ten_sixes_impossible. Qed.

(** Directed hits per row, without assuming that the four exceptional
    labels are ordered in any particular way. *)
Definition measured F (w:Z->Z) R :=
 tally (fun x=>if memb x R then tally (fun y=>w (qxy F x y)) (strip x R) else 0)
       (exceptions F).
Definition demands rs (w:Z->Z) :=
 tally (fun r=>tally (fun q=>w (Z.of_nat q)) (directed r)) rs.
Definition neighbour_bill F w x :=
 tally (fun y=>qxy F x y*w (qxy F x y)) (points (Lx x F)).
Lemma directed_identity F w : Regular 4 F ->
 tally (measured F w) F=tally (neighbour_bill F w) (exceptions F).
Proof.
 intro U. unfold measured. rewrite tally_exchange. apply sum_same. intros x I.
 set (f:=fun y=>w (qxy F x y)).
 assert (A:forall G,tally (fun R=>if memb x R then tally f (strip x R) else 0) G=
                    tally (tally f) (Lx x G)).
 { induction G as [|R G IH];[reflexivity|]. rewrite star_cons.
   destruct (memb x R) eqn:E;cbn [tally];rewrite E,IH;lia. }
 rewrite A. unfold neighbour_bill.
 transitivity (tally (fun T=>tally (fun y=>if memb y T then f y else 0)
                          (points (Lx x F))) (Lx x F)).
 - apply sum_same. intros T J. symmetry. apply (incidence_tally 3);auto using Lx_reg.
 - rewrite tally_exchange. apply sum_same. intros y J. rewrite sum_mark. unfold qxy,Energy.deg,starF,f.
   unfold qxy,Energy.deg,starF;ring.
Qed.
Definition outside56 (q:Z) := if (q=?5)||(q=?6) then 0 else 1.
Definition at6 (q:Z) := if q=?6 then 1 else 0.
Lemma zero_terms (f:nat->Z) L :
 (forall y,In y L -> 0<=f y) ->
 0<=tally f L /\ (tally f L=0 -> forall y,In y L -> f y=0).
Proof.
 induction L as [|a L IH];intros K;[split;[cbn;lia|intros _ y Y;contradiction]|].
 specialize (IH (fun y J=>K _ (or_intror J))). specialize (K _ (in_eq _ _)).
 cbn [tally]. split;[lia|]. intros H y [<-|J];[lia|apply (proj2 IH);auto;lia].
Qed.
Lemma no_other_neighbours F : tally (measured F outside56) F=0 ->
 Regular 4 F -> forall x,In x (exceptions F) -> five_or_six F x.
Proof.
 intros H U x I. rewrite (directed_identity _ _ U) in H.
 assert (P:forall a,0<=neighbour_bill F outside56 a /\
    (neighbour_bill F outside56 a=0 -> forall y,In y (points (Lx a F)) ->
       qxy F a y*outside56 (qxy F a y)=0)).
 { intro a. apply zero_terms. intros y J. unfold outside56.
   destruct (_ || _);unfold qxy,Energy.deg,mass;lia. }
 pose proof (proj2 (zero_terms _ _ (fun a J=>proj1 (P a))) H x I) as G.
 intros y Y. pose proof (proj2 (P x) G y Y) as B.
 pose proof (positive_degree _ _ Y) as D. unfold outside56,qxy in B.
 destruct (Z.eqb_spec (Energy.deg (Lx x F) y) 5),
   (Z.eqb_spec (Energy.deg (Lx x F) y) 6);cbn [orb] in B;unfold Energy.deg,mass in *;lia.
Qed.
Theorem second_mock F : Regular 4 F -> mass (exceptions F)=4 ->
 (forall x,In x (exceptions F) -> Energy.deg F x=16) ->
 (forall w, tally (measured F w) F=demands (records 10 6) w) -> False.
Proof.
 intros U M D G. pose proof (G outside56) as B. change (tally (measured F outside56) F=0) in B.
 pose proof (G at6) as A. change (tally (measured F at6) F=12) in A.
 rewrite (directed_identity _ _ U) in A.
 assert (C:forall X,tally (neighbour_bill F at6) X=6*tally (six_neighbours F) X).
 { induction X as [|x L IH];[reflexivity|].
   assert (J:neighbour_bill F at6 x=6*six_neighbours F x).
   { unfold six_neighbours,neighbour_bill,at6,qxy. rewrite <-sum_mark.
     apply sum_same. intros y I. destruct (Z.eqb_spec (Energy.deg (Lx x F) y) 6);lia. }
   cbn [tally]. lia. }
 rewrite C in A. apply (two_directed_impossible _ _ U M);[|lia].
 intros x I. split;auto. exact (no_other_neighbours _ B U _ I).
Qed.
Print Assumptions directed_identity.
Print Assumptions first_mock.
Print Assumptions second_mock.
