(** A support and degree-moment obstruction for a short triple link. *)
Require Export SplitThirty.
Import ListNotations. Local Open Scope Z_scope.

Lemma meeting_square L : Regular 3 L ->
 4*mass L*mass L-4*ordered L+2*mass L <= 3*square_sum L.
Proof.
 intro U.
 assert (K:forall H,incl H L ->
   tally (fun A=>tally (kernel token A) L) H+
   3*tally (fun A=>tally (kernel (lift unit_price) A) L) H=
   12*mass L*mass H+6*tally (fun A=>mass (miss A L)) H+2*mass H).
 { induction H as [|A H IH];intros J;[unfold mass;cbn;lia|].
   specialize (IH (fun x I=>J _ (or_intror I))). specialize (J A (in_eq _ _)).
   destruct (member_size _ _ U _ J) as [S N]. pose proof (inner3 A L S N) as E.
   rewrite (fixed_self3 L A U J) in E. cbn [tally]. unfold mass in *. cbn [length].
   rewrite Nat2Z.inj_succ. nia. }
 assert (B:pairsum token L+3*pairsum (lift unit_price) L=12*mass L*mass L+6*ordered L+2*mass L)
   by (apply K,incl_refl).
 rewrite (squares _ _ U),token_sum in B. pose proof (second_layer _ U). lia.
Qed.
Lemma lower_short F x : Regular 4 F -> (mx F x<=6)%nat ->
 4*deg F x*deg F x-22*deg F x<=3*square_sum (Lx x F).
Proof.
 intros U H. unfold mx in H. pose proof (Lx_reg x F U) as V.
 pose proof (meeting_square _ V). pose proof (singles_upper _ V).
 unfold singles in *. assert (E:mass (Lx x F)=deg F x)
 by (unfold deg,mass;rewrite Lx_eq,map_length;auto).
 assert (0<=mass (Lx x F)) by (unfold mass;lia).
 pose proof (Z.div_mod (mass (Lx x F)*Z.of_nat (peak (Lx x F))) 2 ltac:(lia)).
 pose proof (Z.mod_pos_bound (mass (Lx x F)*Z.of_nat (peak (Lx x F))) 2 ltac:(lia)).
 nia.
Qed.
Lemma upper_short F x b : Regular 4 F -> (mx F x<=6)%nat ->
 (forall y, In y (points (Lx x F)) -> deg (Lx x F) y<=b) ->
 square_sum (Lx x F) <= (deg F x-13+b)*(3*deg F x)-b*(deg F x-13)*mass (points (Lx x F)).
Proof.
 intros U H M. pose proof (short_link _ _ U H) as A.
 pose proof (incidence_budget _ _ (Lx_reg x F U)) as J.
 assert (E:mass (Lx x F)=deg F x) by (unfold deg,mass;rewrite Lx_eq,map_length;auto).
 rewrite E in J. set (L:=Lx x F) in *. set (d:=deg F x) in *.
 assert (C:forall T,incl T (points L) ->
   tally (fun y=>deg L y*deg L y) T<=(d-13+b)*tally (deg L) T-b*(d-13)*mass T).
 { induction T as [|y T IH];intros K;[unfold mass;cbn;nia|].
   specialize (IH (fun z I=>K z (or_intror I))). specialize (K _ (in_eq _ _)).
   specialize (M _ K). specialize (A _ K).
   pose proof (Z.mul_nonneg_nonneg (b-deg L y) (deg L y-(d-13)) ltac:(lia) ltac:(lia)).
   cbn [tally]. unfold mass in IH |- *. cbn [length]. rewrite Nat2Z.inj_succ. nia. }
 specialize (C _ (incl_refl _)). rewrite J in C. exact C.
Qed.
Theorem short_window F x : Regular 4 F -> (mx F x<=6)%nat ->
 let n:=mass (points (Lx x F)) in
 (deg F x=16 -> 8<=n<=11) /\
 (deg F x=17 -> 9<=n<=10) /\
 (deg F x=18 -> n=9) /\
 (17<=deg F x -> exists y,In y (points (Lx x F)) /\ deg (Lx x F) y=6).
Proof.
 intros U H n. pose proof (short_support _ _ U H) as W.
 pose proof (short_link _ _ U H) as Y. pose proof (lower_short _ _ U H).
 pose proof (upper_short _ _ 6 U H (fun y J=>proj2 (Y y J))) as B.
 cbv zeta in W. fold n in W,B. split;[intro R;rewrite R in *;lia|]. split;[intro R;rewrite R in *;lia|]. split;[intro R;rewrite R in *;lia|].
 intro D. destruct (Exists_dec (fun y=>deg (Lx x F) y=6) (points (Lx x F))
    (fun y=>Z.eq_dec _ _)) as [P|P].
 - apply Exists_exists in P. exact P.
 - rewrite Exists_exists in P.
   assert (M:forall y, In y (points (Lx x F)) -> deg (Lx x F) y<=5).
   { intros y J. specialize (Y y J).
     assert (deg (Lx x F) y<>6) by (intros E;apply P;exists y;auto). lia. }
   pose proof (incidence_budget _ _ (Lx_reg x F U)) as R.
   assert (E:mass (Lx x F)=deg F x) by (unfold deg,mass;rewrite Lx_eq,map_length;auto).
   assert (C:square_sum (Lx x F)<=5*tally (deg (Lx x F)) (points (Lx x F))).
   { unfold square_sum. clear - M. revert M. generalize (points (Lx x F)). intros T M.
     induction T as [|z T IH];[reflexivity|].
     specialize (IH (fun y J=>M y (or_intror J))). specialize (M z (in_eq _ _)).
     assert (0<=deg (Lx x F) z) by (unfold deg,mass;lia). cbn [tally]. nia. }
   rewrite R,E in C. change (Z.of_nat 3) with 3 in C. pose proof (Z.mul_nonneg_nonneg (deg F x-17) (deg F x) ltac:(lia) ltac:(lia)). lia.
Qed.
