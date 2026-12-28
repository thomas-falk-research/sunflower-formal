(** Check arbitrary simultaneous exceptional neighbours on each block. *)
Require Export ColourRates.
Import ListNotations. Local Open Scope Z_scope.
Fixpoint paints (L:list nat) : list (nat->bool) :=
 match L with
 | []=>[fun _=>true]
 | x::xs=>flat_map (fun f=>[fun y=>if Nat.eqb x y then true else f y;
                             fun y=>if Nat.eqb x y then false else f y]) (paints xs)
 end.
Lemma can_paint L (f:nat->bool) :
 exists g, In g (paints L) /\ forall x,In x L -> g x=f x.
Proof.
 induction L as [|x L [g [I E]]].
 - exists (fun _=>true);split;[left;auto|contradiction].
 - exists (fun y=>if Nat.eqb x y then f x else g y). split.
   + apply in_flat_map. exists g. split;auto. destruct (f x);simpl;auto.
   + intros y J. destruct (Nat.eqb_spec x y);[congruence|]. apply E. destruct J;congruence.
Qed.
Definition base_rate D b c d :=
 let Y:=[b;c;d] in
 let a:=rowmask (ink D Y [c;d]) in let e:=rowmask (ink D Y [b;d]) in
 let u:=rowmask (ink D Y [b;c]) in
 let i:=ct D Y [b] in let j:=ct D Y [c] in let k:=ct D Y [d] in
 fun f:nat->bool => rate (f b) (f c) (f d) a e u i j k.
Definition read_rate D A :=
 match A with [b;c;d]=>base_rate D b c d | _=>fun _:nat->bool=> -6000 end.
Definition credit_block n := 1000*Z.of_nat n-7141.
Definition audit_colours K :=
 let D:=fam K in
 let V:=map (read_rate D) D in
 forallb (fun f=>credit_block (length K)<=?tally (fun h=>h f) V) (paints (points D)) &&
 forallb (fun A=>let w:=read_rate D A in
   forallb (fun b=>forallb (fun c=>forallb (fun d=>
   if seteqf A [b;c;d] then
     let u:=base_rate D b c d in forallb (fun f=>w f=?u f) (paints A)
   else true) A) A) A) D.
Lemma coloured_blocks : forallb audit_colours catalogue=true.
Proof. exact (eq_refl true <: forallb audit_colours catalogue=true). Qed.
Lemma read_agrees D A f g : (forall x,In x A -> f x=g x) -> read_rate D A f=read_rate D A g.
Proof.
 destruct A as [|b [|c [|d [|z P]]]];try reflexivity.
 intros E. unfold read_rate,base_rate. rewrite (E b),(E c),(E d) by (simpl;auto);auto.
Qed.
Lemma rate_book K f : In K catalogue ->
 credit_block (length K)<=tally (fun A=>read_rate (fam K) A f) (fam K) /\
 forall A b c d, In A (fam K) -> SetEq A [b;c;d] -> read_rate (fam K) A f=base_rate (fam K) b c d f.
Proof.
 intro I. pose proof coloured_blocks as P. rewrite forallb_forall in P.
 specialize (P _ I). apply andb_true_iff in P as [P W]. split.
 - destruct (can_paint (points (fam K)) f) as (g&J&E).
   rewrite forallb_forall in P. specialize (P _ J). apply Z.leb_le in P. rewrite tally_image in P.
   eapply Z.le_trans;[exact P|]. apply Z.eq_le_incl,sum_same.
   intros A L. apply read_agrees. intros x X. apply E,in_points. exists A;auto.
 - intros A b c d J Q.
   rewrite forallb_forall in W;specialize (W _ J).
   rewrite forallb_forall in W;specialize (W b (proj2 Q _ (in_eq _ _))).
   rewrite forallb_forall in W;specialize (W c (proj2 Q _ (or_intror (or_introl eq_refl)))).
   rewrite forallb_forall in W;specialize (W d (proj2 Q _ (or_intror (or_intror (or_introl eq_refl))))).
   rewrite (proj2 (seteqf_correct _ _) Q),forallb_forall in W.
   destruct (can_paint A f) as (g&G&E). specialize (W _ G). apply Z.eqb_eq in W.
   rewrite <-(read_agrees _ _ _ _ E),W. apply (read_agrees _ [b;c;d]).
   intros x X. apply E,(proj2 Q),X.
Qed.
Print Assumptions rate_book.
