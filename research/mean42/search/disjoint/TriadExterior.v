(** A projection sunflower on three one-slot traces survives when all
    exterior labels agree. Two visible witnesses suffice to force that. *)
Require Export ForcedExterior.
From Coq Require Import List Arith.
From Sunflower Require Import Sets Sunflower.
Import ListNotations.

Lemma lift_core x a b k : SetEq (inter a b) k ->
 SetEq (inter (x::a) (x::b)) (x::k).
Proof.
 intros [P Q];split;intros z Z.
 - apply in_inter_iff in Z. cbn [In] in Z |- *.
   destruct Z as ([E|M]&[D|N]);auto. right;apply P,in_inter_iff;auto.
 - apply in_inter_iff. cbn [In] in Z |- *. destruct Z as [->|Y];auto.
   apply Q,in_inter_iff in Y;tauto.
Qed.
Lemma visible_ne x a b : ~In x a -> ~In x b -> ~SetEq a b -> ~SetEq (x::a) (x::b).
Proof.
 intros A B D [P Q]. apply D;split;intros z Z.
 - specialize (P z (or_intror Z)). destruct P as [<-|Y];tauto.
 - specialize (Q z (or_intror Z)). destruct Q as [<-|Y];tauto.
Qed.
Theorem triad_obstruction F s t a b c x y z :
 ~ContainsKSunflower 3 F -> occurs6 F s -> occurs6 F t ->
 occurs6 F (x::a) -> occurs6 F (y::b) -> occurs6 F (z::c) ->
 ~In x s -> ~In y s -> ~In y t -> ~In z t ->
 ~In x b -> ~In y a -> ~In y c -> ~In z b ->
 ~SetEq a b -> ~SetEq a c -> ~SetEq b c ->
 contact6 s a b -> contact6 t b c -> contact6 a b c -> False.
Proof.
 intros U S T A B C X Y V Z P Q K L D E G I J [M N].
 pose proof (outside_same _ _ _ _ _ _ U S A B X Y P Q I) as R.
 pose proof (outside_same _ _ _ _ _ _ U T B C V Z K L J) as W.
 subst x z.
 apply U. exists [y::a;y::b;y::c]. split.
 - intros r [<-|[<-|[<-|[]]]];assumption.
 - split;[reflexivity|]. exists (y::inter b c).
   pose proof (lift_core y _ _ _ M) as M1.
   pose proof (lift_core y _ _ _ N) as N1.
   pose proof (lift_core y b c _ (SetEq_refl _)) as O1.
   split.
   + constructor.
     * intros r [<-|[<-|[]]];apply visible_ne;auto.
     * constructor;[|constructor;[intros r []|constructor]].
       intros r [<-|[]];apply visible_ne;auto.
   + intros i j [<-|[<-|[<-|[]]]] [R|[R|[R|[]]]] H;subst j;
       try contradiction;try assumption;
       (eapply SetEq_trans;[apply inter_comm_SetEq|assumption]).
Qed.
