(** Two repeated non-two-colourable systems on disjoint supports force
    every other row to meet one of the four attaching points. *)
From Coq Require Import List Arith Lia Bool.
From Sunflower Require Import Sets Sunflower LowerBound Reflect F23.
Import ListNotations. Local Open Scope nat_scope.

Definition repeated49 (F:Family) a b (D:Family) :=
 forall t,In t D -> ~In a t /\ ~In b t /\ In (a::t) F /\ In (b::t) F.
Definition solid49 (D:Family) :=
 forall W, exists t,In t D /\ (Subset t W \/ Disjoint t W).

Lemma forbidden49 F a b c t : ~ContainsKSunflower 3 F ->
 In a F -> In b F -> In c F -> ~SetEq a b -> ~SetEq a c -> ~SetEq b c ->
 SetEq (inter a b) t -> SetEq (inter a c) t -> SetEq (inter b c) t -> False.
Proof.
 intros N A B C H J K R S T. apply N,sunflower3b_complete.
 unfold sunflower3b;apply existsb_exists;exists a;split;auto.
 apply existsb_exists;exists b;split;auto. apply existsb_exists;exists c;split;auto.
 unfold sunflower_tripleb;rewrite !andb_true_iff,!negb_true_iff,<- !Bool.not_true_iff_false,
   !seteqb_correct. split;[split;[tauto|eapply SetEq_trans;[exact R|apply SetEq_sym,S]]|eapply SetEq_trans;[exact R|apply SetEq_sym,T]].
Qed.

Lemma escape49 F a b D W : ~ContainsKSunflower 3 F -> In W F ->
 a<>b -> ~In a W -> ~In b W -> repeated49 F a b D -> solid49 D ->
 exists t,In t D /\ Disjoint t W.
Proof.
 intros N I E A B P S. destruct (S W) as (t&T&[H|H]);[|eauto].
 destruct (P t T) as (X&Y&J&K). exfalso.
 apply (forbidden49 _ _ _ _ t N J K I).
 - intro O;pose proof (proj1 O a (in_eq _ _)) as [Q|Q];congruence.
 - intro O;apply A,O;left;auto.
 - intro O;apply B,O;left;auto.
 - split;intros x G;[apply in_inter_iff in G as [[<-|G] [D1|D1]];auto;congruence|
     apply in_inter_iff;split;right;auto].
 - split;intros x G;[apply in_inter_iff in G as [[<-|G] L];auto;contradiction|
     apply in_inter_iff;split;[right;auto|apply H,G]].
 - split;intros x G;[apply in_inter_iff in G as [[<-|G] L];auto;contradiction|
     apply in_inter_iff;split;[right;auto|apply H,G]].
Qed.

Theorem twin49 F a b c d D E W : ~ContainsKSunflower 3 F -> In W F ->
 a<>b -> c<>d -> repeated49 F a b D -> repeated49 F c d E ->
 solid49 D -> solid49 E ->
 (forall t u,In t D -> In u E -> Disjoint (a::t) (c::u)) ->
 ~Disjoint [a;b;c;d] W.
Proof.
 intros N I M Q P G H K X Y.
 assert (A:~In a W) by (intro J0;apply (Y a);cbn;auto).
 assert (B:~In b W) by (intro J0;apply (Y b);cbn;auto).
 assert (C:~In c W) by (intro J0;apply (Y c);cbn;auto).
 assert (R:~In d W) by (intro J0;apply (Y d);cbn;auto).
 destruct (escape49 _ _ _ _ _ N I M A B P H) as (t&T&V).
 destruct (escape49 _ _ _ _ _ N I Q C R G K) as (u&U&Z).
 specialize (X _ _ T U). destruct (P _ T) as (_&_&J&_). destruct (G _ U) as (_&_&J1&_).
 assert (V1:Disjoint (a::t) W) by (intros x [<-|O] Y1;[contradiction|apply (V x O Y1)]).
 assert (V2:Disjoint (c::u) W) by (intros x [<-|O] Y1;[contradiction|apply (Z x O Y1)]).
 apply (forbidden49 _ _ _ _ [] N J J1 I).
 - intro S;apply (X a);[left|apply S;left];auto.
 - intro S;apply A,S;left;auto.
 - intro S;apply C,S;left;auto.
 - rewrite (Disjoint_inter_empty X);apply SetEq_refl.
 - rewrite (Disjoint_inter_empty V1);apply SetEq_refl.
 - rewrite (Disjoint_inter_empty V2);apply SetEq_refl.
Qed.
