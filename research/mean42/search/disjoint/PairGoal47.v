(** Reduce order 74 to two explicit pairs of demands. The small
    singleton groups are at a,b and the large ones at c,d. *)
Require Export Six47.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Definition small_six47 (z:list nat*Counts) :=
 existsb (fun y=>list_eq_dec49 (fst z) (fst y) && eq6_49 (snd z) (snd y)) six_shapes47.
Definition demands47 a b c d t :=
 (7<=?c)&&(c<=?d)&&(d<=?10)&&
 (((c+d=?17)&&(15<=?a+b+t)&&(1<=?t)) || ((c+d=?18)&&(14<=?a+b+t))).
Definition fits_goal47 (z:list nat*Counts) :=
 small_six47 z ||
 match fst z with
 | [a;b;c;d] => demands47 a b c d (Profiles.i (snd z))
 | _ => false
 end.
Lemma all_goals47 : forallb fits_goal47 shapes47=true.
Proof. vm_compute;reflexivity. Qed.

Definition pair_goal47 F R a b c d :=
 7<=s F R c /\ s F R c<=s F R d /\ s F R d<=10 /\
 ((s F R c+s F R d=17 /\ 15<=s F R a+s F R b+pair F R a b /\ 1<=pair F R a b) \/
  (s F R c+s F R d=18 /\ 14<=s F R a+s F R b+pair F R a b)).

Theorem two_demands47 F R : Regular 4 F -> In R F -> 72<=length F ->
 length (Meeting R F)=47 -> exists a b c d,
 Frame R a b c d /\ In (root49 F R a b c d) shapes47 /\ pair_goal47 F R a b c d.
Proof.
 intros U I L M. destruct (shape_at47 _ _ U I L M) as (a&b&c&d&H&V).
 pose proof all_goals47 as P. apply forallb_forall with (x:=root49 F R a b c d) in P;auto.
 unfold fits_goal47 in P. apply orb_true_iff in P as [P|P].
 - unfold small_six47 in P;apply existsb_exists in P as ([T p]&J&E).
   apply andb_true_iff in E as [A B];cbn [fst snd] in A,B.
   apply eq6_sound49 in B. unfold list_eq_dec49 in A.
   destruct (list_eq_dec _ _ _) as [D|D];try discriminate.
   unfold root49 in D,B;cbn [fst snd] in D,B. subst T p.
   destruct (move_root49 _ _ _ _ _ _ U I H) as (F1&Y&Q&R1&R2).
   rewrite R1 in J. exfalso;exact (run_root47 _ _ _ _ _ _ Q (eq_trans R2 M) J).
 - exists a,b,c,d;split;auto;split;auto.
   cbn [root49 fst snd ps Profiles.i] in P. unfold demands47 in P.
   rewrite !andb_true_iff,!orb_true_iff,!andb_true_iff,!Nat.eqb_eq,!Nat.leb_le in P.
   unfold pair_goal47;tauto.
Qed.

Theorem g4_73_of_two_demands :
 (forall F R a b c d, Regular 4 F -> length F=74 -> In R F ->
   length (Meeting R F)=47 -> Frame R a b c d -> pair_goal47 F R a b c d -> False) ->
 GAtMost 4 73.
Proof.
 intros H;apply g4_73_of_no47;intros F R U N I M.
 destruct (two_demands47 _ _ U I ltac:(lia) M) as (a&b&c&d&K&_&V).
 exact (H _ _ _ _ _ _ U N I M K V).
Qed.
