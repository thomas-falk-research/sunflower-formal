(** Completions of pairs inside singleton cells. *)
Require Export Venn.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Definition completes G P t:= ~In t P /\ present G (t::P).
Definition doubled G P:=exists u v, completes G P u /\ completes G P v /\ u<>v.
Definition completesb G P t:=negb (memb t P) && existsb (seteqf (t::P)) G.
Definition doubledb G X P:=let W:=filter (completesb G P) X in
 existsb (fun u=>existsb (fun v=>negb (u=?v)) W) W.
Definition labels_at K :=
 let G:=fam K in let X:=points G in
 if 9<=?length K then
 forallb (fun P=>if length P=?2 then existsb (completesb G P) X &&
 (if length K=?10 then doubledb G X P else true) else true) (subs_le 2 X) &&
 forallb (fun H=>if 3<=?length H then
  forallb (fun u=>existsb (fun P=>if (length P=?2) && Reflect.subsetb P H then
   (doubledb G X P || ((length H=?3)&&(memb u H || completesb G P u))) else false)
  (subs_le 2 X)) X else true) (subs_le 6 X)
 else true.
Lemma label_table : forallb labels_at catalogue=true.
Proof. exact (eq_refl true <: forallb labels_at catalogue=true). Qed.
Lemma label_entry K : In K catalogue -> 9<=length K ->
 let G:=fam K in let X:=points G in
 (forall P, In P (subs_le 2 X) -> length P=2 ->
  (exists u, completes G P u) /\ (length K=10 -> doubled G P)) /\
 (forall H,In H (subs_le 6 X) -> 3<=length H -> forall u, In u X ->
  exists P, length P=2 /\ incl P H /\ NoDup P /\
    (doubled G P \/ (length H=3 /\ (In u H \/ completes G P u)))).
Proof.
 intros I L G X.
 assert (A:forall P u,completesb G P u=true -> completes G P u).
 { intros P u;unfold completesb;rewrite andb_true_iff,negb_true_iff,<-Bool.not_true_iff_false,
   memb_true_iff,existsb_exists. intros (N&V&J&D). apply seteqf_correct in D. split;[auto|exists V;auto]. }
 assert (B:forall P,doubledb G X P=true -> doubled G P).
 { intros P T;apply existsb_exists in T as (u&U&T);apply existsb_exists in T as (v&V&T).
   apply filter_In in U,V. rewrite negb_true_iff,Nat.eqb_neq in T.
   exists u,v;intuition. }
 pose proof label_table as E;rewrite forallb_forall in E;specialize (E _ I).
 unfold labels_at in E;cbv zeta in E;fold G X in E;apply Nat.leb_le in L;rewrite L,andb_true_iff in E.
 destruct E as [C D];rewrite forallb_forall in C,D. split.
 - intros P J V;specialize (C _ J);rewrite V,Nat.eqb_refl,andb_true_iff in C.
   destruct C as [C T]. apply existsb_exists in C as (u&_&M);split;[exists u;auto|].
   intros W;rewrite W,Nat.eqb_refl in T;auto.
 - intros H J V u U. specialize (D _ J);apply Nat.leb_le in V;rewrite V,forallb_forall in D.
   specialize (D _ U);apply existsb_exists in D as (P&T&M).
   destruct ((length P=?2) && Reflect.subsetb P H) eqn:Q;[|discriminate].
   rewrite andb_true_iff,Nat.eqb_eq,Reflect.subsetb_correct in Q.
   destruct Q as [M1 M2]. apply orb_true_iff in M as M3. exists P. split;auto. split;[exact M2|]. split.
   + apply (@subs_le_elem_NoDup _ _ _ (points_NoDup _) T).
   + destruct M3 as [W|W];[left;auto|right].
     rewrite andb_true_iff,Nat.eqb_eq,orb_true_iff,memb_true_iff in W;intuition.
Qed.
