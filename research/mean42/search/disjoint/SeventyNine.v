(** Exclude 80 unrestricted rows via four consecutive groups. *)
Require Export PathPairs.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Lemma pad80 (S:row) : NoDup S -> length S<=4 ->
 exists a b c d,NoDup [a;b;c;d] /\ incl S [a;b;c;d].
Proof.
 intros N L. destruct S as [|a [|b [|c [|d [|e M]]]]];try solve [simpl in L;lia].
 - exists 0,1,2,3;split;[repeat constructor;simpl;intuition discriminate|apply incl_nil].
 - exists a,(a+1),(a+2),(a+3);split;[repeat constructor;simpl;lia|].
   intros t [<-|[]];simpl;auto.
 - assert (a<>b) by (inversion N;simpl in *;intuition).
   exists a,b,(a+b+1),(a+b+2);split;[repeat constructor;simpl;lia|].
   intros t [<-|[<-|[]]];simpl;auto.
 - exists a,b,c,(a+b+c+1). split.
   + repeat match goal with | H:NoDup (_::_) |- _ => inversion H;subst;clear H end.
     simpl in *;repeat constructor;simpl;lia.
   + intros t [<-|[<-|[<-|[]]]];simpl;auto.
 - exists a,b,c,d;split;auto;apply incl_refl.
Qed.
Lemma no_square80 A B S : square80 A B S -> NoDup S -> length S<=4 -> False.
Proof.
 intros W N L. destruct (pad80 _ N L) as (a&b&c&d&T&I).
 assert (H:NoDup [a;c;b;d] /\ NoDup [a;d;b;c]).
 { repeat match goal with | M:NoDup (_::_) |- _ => inversion M;subst;clear M end.
   simpl in *;split;repeat constructor;simpl;intuition congruence. }
 pose proof (pair_split80 _ _ _ _ _ _ _ W T).
 pose proof (pair_split80 _ _ _ _ _ _ _ W (proj1 H)).
 pose proof (pair_split80 _ _ _ _ _ _ _ W (proj2 H)).
 destruct W as (J&X&Y&V&_).
 assert (R:Regular 4 A).
 { apply (reg_sub _ _ _ (proj1 J));[apply (NoDup_app_remove_r A B),simple,J|apply incl_appl,incl_refl]. }
 assert (Q:Regular 4 B).
 { apply (reg_sub _ _ _ (proj1 (rev80 _ _ J)));[apply (NoDup_app_remove_r B A),simple,rev80,J|apply incl_appl,incl_refl]. }
 pose proof (bucket_cover _ _ _ _ _ _ R ltac:(intros r G;apply V,in_app_iff;auto) T I).
 pose proof (bucket_cover _ _ _ _ _ _ Q ltac:(intros r G;apply V,in_app_iff;auto) T I).
 unfold complementary in *;lia.
Qed.
Theorem exclude80 F : Regular 4 F -> length F=80 -> False.
Proof.
 intros U L. destruct (small_square F (conj U L)) as (A&B&S&W&N&K).
 exact (no_square80 _ _ _ W N K).
Qed.
Theorem g4_79 : GAtMost 4 79.
Proof.
 intros F U D N. destruct (le_dec (length F) 79);auto.
 destruct (take_rows F 80 (conj U (conj D N)) ltac:(lia)) as (Y&L&_).
 exfalso;exact (exclude80 _ Y L).
Qed.
