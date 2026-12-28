(** Every other split position forces a common exterior point in all
    corresponding singleton cells if the centre is replaced. *)
Require Export ExteriorRates.
Import ListNotations. Local Open Scope Z_scope.
Definition selected_cells D Y (f:nat->bool) b :=
 if f b then cell D Y [b] else [].
Definition possible (L:Family) Y (u v w:row) :=
 match L with
 | [] => true
 | A::_ => existsb (fun q=> negb (memb q u || memb q v || memb q w) &&
                  forallb (memb q) L) (setminus A Y)
 end.
Definition quote_at D b c d :=
 let Y:=[b;c;d] in
 let u:=ink D Y [c;d] in let v:=ink D Y [b;d] in let w:=ink D Y [b;c] in
 let i:=ct D Y [b] in let j:=ct D Y [c] in let k:=ct D Y [d] in
 fun f:nat->bool =>
 let hi:=ordinaryRate (f b) (f c) (f d) (rowmask u) (rowmask v) (rowmask w) i j k in
 let lo:=novelRate (f b) (f c) (f d) (rowmask u) (rowmask v) (rowmask w) i j k in
 if possible (selected_cells D Y f b ++ selected_cells D Y f c ++ selected_cells D Y f d)
    Y u v w then Z.min hi lo else hi.
Definition read_quote D A :=
 match A with [b;c;d]=>quote_at D b c d | _=>fun _:nat->bool=> -6000 end.
Definition target_block n := 24000*(Z.of_nat n-7).
Definition audit_quotes K :=
 let D:=fam K in
 let V:=map (read_quote D) D in
 forallb (fun f=>target_block (length K)<=?tally (fun h=>h f) V) (paints (points D)) &&
 forallb (fun A=>let w:=read_quote D A in
   forallb (fun b=>forallb (fun c=>forallb (fun d=>
   if seteqf A [b;c;d] then
     let u:=quote_at D b c d in forallb (fun f=>w f=?u f) (paints A)
   else true) A) A) A) D.
Lemma cert_blocks : forallb audit_quotes catalogue=true.
Proof. exact (eq_refl true <: forallb audit_quotes catalogue=true). Qed.
Lemma quote_agrees D A f g : (forall x,In x A -> f x=g x) -> read_quote D A f=read_quote D A g.
Proof.
 destruct A as [|b [|c [|d [|z P]]]];try reflexivity.
 intros E. unfold read_quote,quote_at,selected_cells. rewrite (E b),(E c),(E d) by (simpl;auto);auto.
Qed.
Lemma quote_book K f : In K catalogue ->
 target_block (length K)<=tally (fun A=>read_quote (fam K) A f) (fam K) /\
 forall A b c d, In A (fam K) -> SetEq A [b;c;d] -> read_quote (fam K) A f=quote_at (fam K) b c d f.
Proof.
 intro I. pose proof cert_blocks as P. rewrite forallb_forall in P.
 specialize (P _ I). apply andb_true_iff in P as [P W]. split.
 - destruct (can_paint (points (fam K)) f) as (g&J&E).
   rewrite forallb_forall in P. specialize (P _ J). apply Z.leb_le in P. rewrite tally_image in P.
   eapply Z.le_trans;[exact P|]. apply Z.eq_le_incl,sum_same.
   intros A L. apply quote_agrees. intros x X. apply E,in_points. exists A;auto.
 - intros A b c d J Q.
   rewrite forallb_forall in W;specialize (W _ J).
   rewrite forallb_forall in W;specialize (W b (proj2 Q _ (in_eq _ _))).
   rewrite forallb_forall in W;specialize (W c (proj2 Q _ (or_intror (or_introl eq_refl)))).
   rewrite forallb_forall in W;specialize (W d (proj2 Q _ (or_intror (or_intror (or_introl eq_refl))))).
   rewrite (proj2 (seteqf_correct _ _) Q),forallb_forall in W.
   destruct (can_paint A f) as (g&G&E). specialize (W _ G). apply Z.eqb_eq in W.
   rewrite <-(quote_agrees _ _ _ _ E),W. apply (quote_agrees _ [b;c;d]).
   intros x X. apply E,(proj2 Q),X.
Qed.
Print Assumptions quote_book.
