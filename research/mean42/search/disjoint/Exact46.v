(** A hypothetical 73-row family has maximum meeting count exactly 46. *)
Require Export LastTwo47 Tight73.
From Sunflower Require Import Sunflower IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Definition needs_two47 (z:list nat*Counts) :=
 let p:=snd z in
 match fst z with
 | [a;b;c;d] =>
   if (c=?7)&&(a+b+Profiles.i p<?16) then
     ((b=?7)&&(d=?10)&&(16<=?a+c+Profiles.j p)&&(1<=?Profiles.j p)) ||
     existsb (fun y=>list_eq_dec49 (fst z) (fst y) && eq6_49 p (snd y)) last_two47
   else true
 | _ => false
 end.
Lemma last_partition47 : forallb needs_two47 shapes47=true.
Proof. vm_compute;reflexivity. Qed.

Theorem exclude_score47_at73 F R : Regular 4 F -> length F=73 -> In R F ->
 length (Meeting R F)=47 -> False.
Proof.
 intros U N I M.
 destruct (two_demands47 _ _ U I ltac:(lia) M) as (a&b&c&d&H&V&X&Y&Z&T).
 assert (K:Frame R c d a b).
 { apply (frame_order _ _ _ _ _ _ _ _ _ H).
   exact (Permutation_app_comm [a;b] [c;d]). }
 destruct ((s F R c=?7)&&(s F R a+s F R b+pair F R a b<?16)) eqn:W.
 - pose proof last_partition47 as Q.
   apply forallb_forall with (x:=root49 F R a b c d) in Q;auto.
   unfold needs_two47 in Q. cbn [root49 fst snd ps Profiles.i Profiles.j] in Q.
   rewrite W in Q. apply orb_true_iff in Q as [D|D].
   + rewrite !andb_true_iff,!Nat.eqb_eq,!Nat.leb_le in D.
     pose proof (frame_acbd _ _ _ _ _ H) as H1.
     assert (A:Frame R b d a c).
     { apply (frame_order _ _ _ _ _ _ _ _ _ H1).
       exact (Permutation_app_comm [a;c] [b;d]). }
     eapply (tight_pair73 _ _ _ _ _ _ U N I M A);lia.
   + apply existsb_exists in D as ([S p]&J&E).
     apply andb_true_iff in E as [A B];cbn [fst snd] in A,B.
     apply eq6_sound49 in B. unfold list_eq_dec49 in A.
     destruct (list_eq_dec _ _ _) as [D|D];try discriminate. subst S p.
     destruct (move_root49 _ _ _ _ _ _ U I H) as (F1&Y1&Q&R1&R2).
     rewrite R1 in J. exact (run_two47 _ _ _ _ _ _ Q (eq_trans R2 M) J).
 - apply andb_false_iff in W. rewrite Nat.eqb_neq,Nat.ltb_ge in W.
   eapply (tight_pair73 _ _ _ _ _ _ U N I M K);lia.
Qed.

Theorem cap46_at73 F : Regular 4 F -> length F=73 ->
 forall R, In R F -> length (Meeting R F)<=46.
Proof.
 intros U N R I. pose proof (cap47_at69 _ U ltac:(lia) R I).
 pose proof (exclude_score47_at73 _ _ U N I);lia.
Qed.

Theorem exact46_at73 F : Regular 4 F -> length F=73 ->
 exists R, In R F /\ length (Meeting R F)=46.
Proof.
 intros U N. destruct (score_window69 _ U ltac:(lia)) as (R&I&D&H).
 pose proof (cap46_at73 _ U N R I);exists R;split;auto;lia.
Qed.

Theorem g4_72_of_no46 :
 (forall F R,Regular 4 F -> length F=73 -> In R F -> length (Meeting R F)<>46) ->
 GAtMost 4 72.
Proof.
 intros H F U D N. destruct (le_dec (length F) 72);auto.
 destruct (take_rows F 73 (conj U (conj D N)) ltac:(lia)) as (Y&L&_).
 destruct (exact46_at73 _ Y L) as (R&I&T). exfalso;exact (H _ _ Y L I T).
Qed.
