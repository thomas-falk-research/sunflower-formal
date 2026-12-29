(** Every exceptional point is charged only once, summing its actual
    incidence prices with a fixed marking across the entire link. *)
Require Export Nine SlotCost ElevenRows.
Import ListNotations. Local Open Scope Z_scope.

Definition loss11 n := if (n<=?13)%nat then 3084 else if (n=?15)%nat then 4341
                       else if (n=?14)%nat then 4284 else 4572.
Definition losses11 F x := loss11 (length (starF x F)).

Theorem whole15 F x : Regular 4 F -> In x (points F) ->
 length (starF x F)=15%nat -> splitb F x=false ->
 tally (fun R=>local_fee false F R x) (starF x F)<=2697.
Proof.
 intros U I D E. destruct (Z_le_gt_dec (tally (fun R=>local_fee false F R x) (starF x F)) 2697);auto.
 exfalso. apply (catalogue15 F x U I D E). intro W.
 pose proof (cost_from_reps _ _ _ _ _ F x maps_ok15 audited15 U D W) as T.
 cbn [slot_limit] in T. lia.
Qed.

Theorem whole16 F x : Regular 4 F -> In x (points F) ->
 length (starF x F)=16%nat -> splitb F x=false ->
 tally (fun R=>local_fee true F R x) (starF x F)<=528.
Proof.
 intros U I D E. destruct (Z_le_gt_dec (tally (fun R=>local_fee true F R x) (starF x F)) 528);auto.
 exfalso. apply (catalogue16 F x U I D E). intro W.
 pose proof (cost_from_reps _ _ _ _ _ F x maps_ok16 audited16 U D W) as T.
 cbn [slot_limit] in T. lia.
Qed.

Lemma star_exception F x : Regular 4 F -> in_band F -> In x (points F) -> splitb F x=false ->
 2400*(Energy.deg F x-14)-756<=ext_account F x+losses11 F x.
Proof.
 intros U B I E. specialize (B x I). unfold losses11,ext_account,Energy.deg,mass in *.
 assert (A:length (starF x F)=13%nat \/ length (starF x F)=14%nat \/
    length (starF x F)=15%nat \/ length (starF x F)=16%nat) by lia.
 unfold pay4. rewrite E. unfold charge.
 destruct A as [A|[A|[A|A]]];rewrite A;cbn [loss11 Nat.eqb Nat.leb].
 - rewrite (tally_const _ _ (-480)) by (intros;reflexivity). unfold mass. rewrite A;lia.
 - rewrite (tally_const _ _ (-360)) by (intros;reflexivity). unfold mass. rewrite A;lia.
 - pose proof (whole15 F x U I A E) as T.
   assert (N:forall L,tally (fun R=> -local_fee false F R x) L= -tally (fun R=>local_fee false F R x) L).
   { intro L;induction L;cbn [tally];lia. }
   rewrite N;lia.
 - pose proof (whole16 F x U I A E) as T.
   assert (N:forall L,tally (fun R=> -local_fee true F R x) L= -tally (fun R=>local_fee true F R x) L).
   { intro L;induction L;cbn [tally];lia. }
   rewrite N;lia.
Qed.

Theorem marked_bound F : Regular 4 F -> in_band F ->
 2400*(4*mass F-14*mass (points F))-756*mass (points F)<=
 tally (losses11 F) (exceptions F).
Proof.
 intros U B.
 assert (G:forall X,incl X (points F) ->
  2400*(tally (Energy.deg F) X-14*mass X)-756*mass X<=
  tally (ext_account F) X+tally (losses11 F) (filter (fun x=>negb (splitb F x)) X)).
 { induction X as [|x X IH];intro J;[reflexivity|].
   specialize (IH (fun a I=>J _ (or_intror I))). specialize (J _ (in_eq _ _)).
   cbn [tally filter]. destruct (splitb F x) eqn:E;cbn [negb tally].
   - pose proof (ext_account_split _ _ U B J E). unfold mass in *. cbn [length]. lia.
   - pose proof (star_exception _ _ U B J E). unfold mass in *. cbn [length]. lia. }
 specialize (G _ (incl_refl _)). fold (exceptions F) in G.
 rewrite (incidence_budget _ _ U) in G. pose proof (star_total _ U B). lia.
Qed.
Print Assumptions marked_bound.
