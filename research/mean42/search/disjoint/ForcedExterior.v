(** A forced edge between width-three traces propagates the exterior label. *)
From Coq Require Import List Arith.
From Sunflower Require Import Sets Sunflower.
Import ListNotations.

Definition occurs6 F A := exists r, In r F /\ SetEq A r.
Definition contact6 s a b := SetEq (inter s a) (inter a b) /\
 SetEq (inter s b) (inter a b).

Lemma outside_same F s a b x y :
 ~ ContainsKSunflower 3 F ->
 occurs6 F s -> occurs6 F (x::a) -> occurs6 F (y::b) ->
 ~ In x s -> ~ In y s -> ~ In x b -> ~ In y a ->
 contact6 s a b -> x=y.
Proof.
 intros U S A B X Y K J (M&N). destruct (Nat.eq_dec x y) as [D|D];auto.
 exfalso;apply U. exists [s;x::a;y::b]. split.
 - intros r [<-|[<-|[<-|[]]]];assumption.
 - split;[reflexivity|]. exists (inter a b).
   assert (O:SetEq (inter s (x::a)) (inter a b)).
   { eapply SetEq_trans;[|exact M]. split;intros z P;apply in_inter_iff in P;
     apply in_inter_iff;cbn [In] in *;intuition congruence. }
   assert (P:SetEq (inter s (y::b)) (inter a b)).
   { eapply SetEq_trans;[|exact N]. split;intros z Q;apply in_inter_iff in Q;
     apply in_inter_iff;cbn [In] in *;intuition congruence. }
   assert (Q:SetEq (inter (x::a) (y::b)) (inter a b)).
   { split;intros z Q;apply in_inter_iff in Q;apply in_inter_iff;cbn [In] in *;intuition congruence. }
   split.
   + constructor.
     * intros t [<-|[<-|[]]] [_ L];[apply X,L|apply Y,L];left;auto.
     * constructor;[|constructor;[intros z []|constructor]].
       intros t [<-|[]] [L _];specialize (L x (in_eq _ _));cbn [In] in L;intuition.
   + intros z w [<-|[<-|[<-|[]]]] [E|[E|[E|[]]]] W;subst w;
       try contradiction;try assumption;
       (eapply SetEq_trans;[apply inter_comm_SetEq|assumption]).
Qed.

Theorem duplicated_trace F s a b x y z :
 ~ ContainsKSunflower 3 F ->
 occurs6 F s -> occurs6 F (x::a) -> occurs6 F (y::a) -> occurs6 F (z::b) ->
 ~ In x s -> ~ In y s -> ~ In z s ->
 ~ In x b -> ~ In y b -> ~ In z a ->
 contact6 s a b -> ~SetEq (x::a) (y::a) -> False.
Proof.
 intros U S X Y Z H I J M N O C D.
 pose proof (outside_same _ _ _ _ _ _ U S X Z H J M O C).
 pose proof (outside_same _ _ _ _ _ _ U S Y Z I J N O C).
 subst;apply D,SetEq_refl.
Qed.

Example control_contact : contact6 [0;1;7;8] [0;1;10] [0;1;11].
Proof. vm_compute. repeat split;auto. Qed.
Example control_noncontact : ~contact6 [0;1;7;8] [0;1;10] [0;2;11].
Proof.
 intros [[I _] _]. specialize (I 1 ltac:(vm_compute;auto)).
 vm_compute in I;intuition discriminate.
Qed.
