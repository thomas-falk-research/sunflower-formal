(** A hypothetical 72-row family has a root in the residual list.
    The remaining score-46 cases are an explicit proof obligation. *)
Require Export Shapes46 StrongPair46.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Definition rejected46 (q:list nat*Counts) :=
 match fst q with
 | [a;b;c;d] =>
   let v:=Profiles.i (snd q) in
   (7<=?c)&&(c<=?d)&&(d<=?10)&&(17<=?c+d)&&(c+d<=?19)&&
   (31<=?c+d+(a+b+v))&&(negb (c+d=?17)||(1<=?v))
 | _ => false
 end.
Definition remaining46 := filter (fun q=>negb (rejected46 q)) shapes46.
Lemma count46 : length shapes46=86 /\ length remaining46=46.
Proof. vm_compute;split;reflexivity. Qed.

Lemma keep46 F R a b c d : Regular 4 F -> length F=72 -> In R F ->
 length (Meeting R F)=46 -> Frame R a b c d ->
 In (root49 F R a b c d) shapes46 -> In (root49 F R a b c d) remaining46.
Proof.
 intros U N I M H V. apply filter_In;split;auto.
 apply negb_true_iff,not_true_is_false;intro Q.
 cbn [root49 fst snd ps Profiles.i rejected46] in Q.
 rewrite !andb_true_iff,orb_true_iff,negb_true_iff,Nat.eqb_neq,!Nat.leb_le in Q.
 assert (K:Frame R c d a b).
 { apply (frame_order _ _ _ _ _ _ _ _ _ H).
   exact (Permutation_app_comm [a;b] [c;d]). }
 apply (strong_pair46 _ _ _ _ _ _ U N I M K);lia.
Qed.

Theorem residual46 F : Regular 4 F -> length F=72 ->
 exists R a b c d,In R F /\ length (Meeting R F)=46 /\ Frame R a b c d /\
 In (root49 F R a b c d) remaining46.
Proof.
 intros U N. destruct (forced_shapes72 _ U N) as (R&I&M&a&b&c&d&H&V).
 exists R,a,b,c,d;split;auto;split;auto;split;auto.
 exact (keep46 _ _ _ _ _ _ U N I M H V).
Qed.

Theorem g4_71_of_remaining46 :
 (forall F R a b c d, Regular 4 F -> length F=72 -> In R F ->
   length (Meeting R F)=46 -> Frame R a b c d ->
   In (root49 F R a b c d) remaining46 -> False) ->
 GAtMost 4 71.
Proof.
 intros K. apply g4_71_of_shapes46.
 intros F R U N I M (a&b&c&d&H&V).
 exact (K _ _ _ _ _ _ U N I M H (keep46 _ _ _ _ _ _ U N I M H V)).
Qed.
