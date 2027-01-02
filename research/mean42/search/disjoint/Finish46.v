(** The thinned plans still ask for the true cell multiplicities.
    The search lemma can use an arbitrary sublist of the tasks. *)
Require Export FinalSearch46.
Import ListNotations. Local Open Scope nat_scope.

Lemma final_in46 p H : incl (final_plan46 p H) (plan49 p H).
Proof.
 unfold final_plan46. destruct (small_end46 p) eqn:E;[|apply incl_refl].
 unfold small_end46 in E;rewrite !andb_true_iff,!Nat.eqb_eq in E.
 destruct E as [[I J] K]. intros t T. unfold plan49.
 rewrite I,J,K. apply in_app_iff;right;cbn [In] in *;tauto.
Qed.
Lemma final_get46 S p H :
 In (S,p) ends46 -> In H (subs_le 4 root4) ->
 1+Profiles.pairs p+fold_right Nat.add 0 S+length H=46 ->
 valid49 (final_plan46 p H)=true /\ walk49 S (final_plan46 p H) 4 [root4]=true.
Proof.
 intros V I L. pose proof check_ends46 as C.
 apply forallb_forall with (x:=(S,p)) in C;[|exact V].
 cbn [fst snd] in C. unfold final_test46,final_plan46 in *.
 destruct (small_end46 p) eqn:E.
 - apply andb_true_iff,C.
 - apply forallb_forall with (x:=H) in C;[|exact I].
   rewrite L in C;apply andb_true_iff,C.
Qed.
Lemma run_final46 F R a b c d :
 marked49 F R [a;b;c;d] -> length (Meeting R F)=46 ->
 In ([a;b;c;d],ps F R 0 1 2 3) ends46 -> False.
Proof.
 intros U T V. pose proof (root_total46 _ _ _ _ _ _ U T) as L.
 destruct (final_get46 _ _ _ V (chosen49 F R) L) as [Q H].
 destruct U as (A&B&C&D).
 assert (J:based49 F 4 [root4]).
 { intros r [<-|[]];split;[exists R;split;auto;apply SetEq_sym,C|].
   split;[exists 0,1;unfold root4;cbn;lia|intros i P;apply (root_mem49 _ _ C),C,P]. }
 apply (walk_sound49 _ F R _ _ _ (conj A (conj B (conj C D))) eq_refl J ltac:(lia) Q);[|exact H].
 intros t m Z;split;[apply (plan_counts49 _ _ A B C),(final_in46 _ _),Z|].
 intros x [<-|[]] W. apply (proj1 (proj2 (proj2 (valid_task49 _ _ (tasks49 _ _ Q Z))))).
 eapply SetEq_trans;[|exact W];apply equiv;intro i;rewrite in_inter_iff;tauto.
Qed.
