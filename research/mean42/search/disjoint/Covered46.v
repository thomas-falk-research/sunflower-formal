(** Ten further cases where every exterior base has a pair cover
    of insufficient capacity at point zero. *)
Require Export Bare46.
Import ListNotations. Local Open Scope nat_scope.
Definition covered46 := [
 ([5;6;6;10],cnt 3 3 2 3 2 2);
 ([6;6;6;9],cnt 3 3 2 3 2 2);
 ([6;6;6;10],cnt 3 3 1 3 2 2);
 ([6;6;7;9],cnt 3 2 2 2 2 2);
 ([6;6;7;9],cnt 3 3 3 3 3 0);
 ([6;6;8;8],cnt 3 2 2 2 2 2);
 ([6;6;8;8],cnt 3 3 3 3 3 0);
 ([7;7;8;8],cnt 1 2 2 2 2 2);
 ([7;7;8;8],cnt 2 2 2 2 2 2);
 ([7;7;8;8],cnt 3 2 2 2 2 2)].
Lemma valid_more46 : forallb (fun q=>forallb (fun H=>valid49 (plan49 (snd q) H))
 (subs_le 4 root4)) covered46=true.
Proof. vm_compute;reflexivity. Qed.
Lemma direct_more46 : forallb (fun q=>try46 (fst q) (snd q)) covered46=true.
Proof. vm_compute;reflexivity. Qed.
Lemma choose_more46 S p H :
 In (S,p) covered46 -> In H (subs_le 4 root4) ->
 1+Profiles.pairs p+fold_right Nat.add 0 S+length H=46 ->
 valid49 (plan49 p H)=true /\ walk49 S (plan49 p H) 4 [root4]=true.
Proof.
 intros V I L.
 assert (from_list:forall (Y:Type) (l:list Y) (f:Y->bool) x,
    forallb f l=true -> In x l -> f x=true).
 { intros Y l f x M;apply forallb_forall;exact M. }
 split.
 - exact (from_list _ _ _ _ (from_list _ _ _ _ valid_more46 V) I).
 - pose proof (from_list _ _ _ _ (from_list _ _ _ _ direct_more46 V) I) as A.
   change ((if 1+Profiles.pairs p+fold_right Nat.add 0 S+length H=?46
      then walk49 S (plan49 p H) 4 [root4] else true)=true) in A.
   rewrite L in A;exact A.
Qed.

Lemma run_more46 F R a b c d :
 marked49 F R [a;b;c;d] -> length (Meeting R F)=46 ->
 In ([a;b;c;d],ps F R 0 1 2 3) covered46 -> False.
Proof.
 intros U T V. pose proof (root_total46 _ _ _ _ _ _ U T) as L.
 destruct (choose_more46 _ _ _ V (chosen49 F R) L) as [Q H].
 destruct U as (A&B&C&D).
 assert (J:based49 F 4 [root4]).
 { intros r [<-|[]];split;[exists R;split;auto;apply SetEq_sym,C|].
   split;[exists 0,1;unfold root4;cbn;lia|intros i P;apply (root_mem49 _ _ C),C,P]. }
 apply (walk_sound49 _ F R _ _ _ (conj A (conj B (conj C D))) eq_refl J ltac:(lia) Q);[|exact H].
 intros t m Z;split;[apply (plan_counts49 _ _ A B C),Z|].
 intros x [<-|[]] W. apply (proj1 (proj2 (proj2 (valid_task49 _ _ (tasks49 _ _ Q Z))))).
 eapply SetEq_trans;[|exact W];apply equiv;intro i;rewrite in_inter_iff;tauto.
Qed.
