Require Export Transport Views.
From Sunflower Require Import Reflect.
Import ListNotations. Local Open Scope nat_scope.
Definition connects D Y b Q :=
 existsb (fun A=>seteqf (setminus A Y) Q) (cell D Y [b]).
Lemma connects_spec D Y b W : connects D Y b W=true -> slice D Y [b] W.
Proof. unfold connects. rewrite existsb_exists. intros (A&I&E);exists A;split;auto;apply seteqf_correct;auto. Qed.
Definition tips D Y b c d q r s :=
 negb (memb q Y) && negb (Nat.eqb q r) && negb (Nat.eqb q s) &&
 connects D Y b [q;r] && connects D Y b [q;s] &&
 connects D Y c [q;r] && connects D Y c [r;s] &&
 connects D Y d [q;s] && connects D Y d [r;s].
Definition shape D Y b c d (u v w:row) :=
 if (9<=?length D)&&(ct D Y [b]=?2)&&(ct D Y [c]=?2)&&(ct D Y [d]=?2) then
 match v,w with
 | r::_,s::_ => existsb (fun q=> tips D Y b c d q r s) (points D)
 | _,_=>true end
 else true.
Definition inspect T D b c d :=
 let Y:=[b;c;d] in
 let u:=ink D Y [c;d] in let v:=ink D Y [b;d] in let w:=ink D Y [b;c] in
 matches (Profiles.lookup T (rowmask u) (rowmask v) (rowmask w))
    (ct D Y [b]) (ct D Y [c]) (ct D Y [d]) && shape D Y b c d u v w.
Definition fine T k :=
 let D:=fam k in
 distinctb D && forallb (fun A=>
   forallb (fun b=>forallb (fun c=>forallb (fun d=>
     if seteqf A [b;c;d] then inspect T D b c d else true) A) A) A) D.
Lemma good_templates : forallb (fine codes) catalogue=true.
Proof. exact (eq_refl true <: forallb (fine codes) catalogue=true). Qed.
Lemma template K : In K catalogue -> Distinct (fam K) /\
 forall A b c d, In A (fam K) -> SetEq A [b;c;d] -> inspect codes (fam K) b c d=true.
Proof.
 intro I. pose proof good_templates as E. rewrite forallb_forall in E.
 specialize (E _ I). unfold fine in E. cbv zeta in E. rewrite andb_true_iff,distinctb_correct in E.
 destruct E as [D W]. split;auto. intros A b c d J P.
 rewrite forallb_forall in W;specialize (W _ J).
 rewrite forallb_forall in W;specialize (W b (proj2 P _ (in_eq _ _))).
 rewrite forallb_forall in W;specialize (W c (proj2 P _ (or_intror (or_introl eq_refl)))).
 rewrite forallb_forall in W;specialize (W d (proj2 P _ (or_intror (or_intror (or_introl eq_refl))))).
 rewrite (proj2 (seteqf_correct _ _) P) in W; exact W.
Qed.
