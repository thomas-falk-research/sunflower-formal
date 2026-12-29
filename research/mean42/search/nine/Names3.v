(** Dictionary of outside labels in order of first occurrence. This is
    constructed for the actual three replacements, including coincidences. *)
Require Export Tasks Projection.
From Coq Require Import NArith.
Import ListNotations. Local Open Scope nat_scope.

Definition tag1 x := occupied x.
Definition tag2 x y :=
 if ne0 y then if N.eqb x y then 1 else 1+tag1 x else 0.
Definition tag3 x y z :=
 if ne0 z then if N.eqb x z then 1 else if N.eqb y z then tag2 x y
 else 1+Nat.max (tag1 x) (tag2 x y) else 0.
Definition record3 x y z i j k :=
 ask (tag1 x) (tag2 x y) (tag3 x y z) i j k.

Definition pool A B C :=
 let x:=rowmask A in let y:=rowmask B in let z:=rowmask C in
 A ++ (if N.eqb x y then [] else B) ++
 (if N.eqb x z || N.eqb y z then [] else C).
Definition at_label (V:list nat) n :=
 match n with 0=>[] | S i=>[nth i V 0] end.
Lemma single_nz q : N.eqb (rowmask [q]) 0=false.
Proof.
 apply N.eqb_neq. change (rowmask [q]<>rowmask []).
 rewrite <-SetEq_mask. intros [G _];exact (G _ (in_eq _ _)).
Qed.
Lemma single_eq q r : N.eqb (rowmask [q]) (rowmask [r])=Nat.eqb q r.
Proof.
 apply boolProp. rewrite N.eqb_eq,<-SetEq_mask,Nat.eqb_eq.
 split;[intros [H _];specialize (H q (in_eq _ _));cbn in H;intuition congruence|intros ->;split;intros v I;exact I].
Qed.
Lemma none_single q : N.eqb (rowmask [q]) (rowmask [])=false.
Proof. apply single_nz. Qed.
Lemma sing_none q : N.eqb (rowmask []) (rowmask [q])=false.
Proof. rewrite N.eqb_sym;apply single_nz. Qed.

Lemma dictionary A B C : length A<=1 -> length B<=1 -> length C<=1 ->
 let x:=rowmask A in let y:=rowmask B in let z:=rowmask C in
 let V:=pool A B C in
 NoDup V /\ length V=Nat.max (tag1 x) (Nat.max (tag2 x y) (tag3 x y z)) /\
 A=at_label V (tag1 x) /\ B=at_label V (tag2 x y) /\ C=at_label V (tag3 x y z).
Proof.
 destruct A as [|a [|a' A]];try (cbn;lia);
 destruct B as [|b [|b' B]];try (cbn;lia);
 destruct C as [|c [|c' C]];try (cbn;lia).
 all: intros HA HB HC;cbv zeta;unfold pool,tag3,tag2,tag1,occupied,ne0;
    rewrite ?none_single,?sing_none,?single_eq,?single_nz;
    repeat match goal with
    | |- context [N.eqb (rowmask [?q]) (rowmask [])] => rewrite (single_nz q)
    | |- context [Nat.eqb ?x ?y] => destruct (Nat.eqb_spec x y);subst
    end;
    cbn;repeat split;repeat constructor;cbn;intuition congruence.
Qed.

Definition read3 F R x a b c :=
 record3 (pigment F R a) (pigment F R b) (pigment F R c)
   (pair F R x a) (pair F R x b) (pair F R x c).
Lemma chart3 F R x a b c : Regular 4 F -> In R F -> Frame R x a b c ->
 let q:=read3 F R x a b c in exists V,
 NoDup (a::b::c::V) /\ 3+length V=width q /\
 tone F R a=at_label V (ra q) /\ tone F R b=at_label V (rb q) /\ tone F R c=at_label V (rc q).
Proof.
 intros G M H. frame_split H.
 assert (S:forall y,In y R -> length (tone F R y)<=1).
 { intros y Y. rewrite tone_size by auto;apply ht_cap;auto. }
 assert (J:forall y,In y R -> forall v,In v (tone F R y) -> ~In v R).
 { intros y Y v V. specialize (S y Y).
   destruct (tone F R y) as [|w [|w' L]] eqn:E;[contradiction| |cbn in S;lia].
   destruct V as [<-|[]]. exact (proj1 (tone_row _ _ _ _ G M Y E)). }
 pose proof (dictionary _ _ _ (S a ltac:(apply inside;auto)) (S b ltac:(apply inside;auto))
      (S c ltac:(apply inside;auto))) as (N&L&A&B&C).
 set (V:=pool (tone F R a) (tone F R b) (tone F R c)) in *.
 assert (T:forall v,In v V -> ~In v R).
 { intros v P. unfold V,pool in P. rewrite !in_app_iff in P.
   destruct P as [P|[P|P]].
   - exact (J a ltac:(apply inside;auto) v P).
   - destruct (N.eqb _ _) in P;[contradiction|exact (J b ltac:(apply inside;auto) v P)].
   - destruct (_ || _)%bool in P;[contradiction|exact (J c ltac:(apply inside;auto) v P)]. }
 exists V. split.
 - assert (D:forall y, In y R -> ~In y V) by (intros y Y P;exact (T _ P Y)).
   assert (~In a V) by (apply D,inside;auto).
   assert (~In b V) by (apply D,inside;auto).
   assert (~In c V) by (apply D,inside;auto).
   repeat constructor;cbn;intuition congruence.
 - split;[unfold width,read3,record3,pigment;cbn [ra rb rc];rewrite L;auto|].
   exact (conj A (conj B C)).
Qed.
