Require Export Crossing.
Import ListNotations. Local Open Scope nat_scope.

Definition ov X Y:=length (inter X Y).
Definition tri X Y Z:=length (inter (inter X Y) Z).
Definition own X Y Z:=setminus (setminus X Y) Z.
Ltac nd := repeat first [apply inter_NoDup|apply setminus_NoDup|apply points_NoDup|assumption].
Lemma ov_swap X Y : NoDup X -> NoDup Y -> ov X Y=ov Y X.
Proof. intros;apply same_len;[nd|nd|intro;sets_in;tauto]. Qed.
Lemma tri_rot X Y Z : NoDup X -> NoDup Y -> tri X Y Z=tri Y Z X.
Proof. intros;apply same_len;[nd|nd|intro;sets_in;tauto]. Qed.
Lemma tri_flip X Y Z : NoDup X -> tri X Y Z=tri X Z Y.
Proof. intros;apply same_len;[nd|nd|intro;sets_in;tauto]. Qed.
Lemma accounting X Y Z : NoDup X ->
 length (own X Y Z)+ov X Y+ov X Z=length X+tri X Y Z.
Proof.
 intro N. pose proof (split_len X Y). pose proof (split_len (setminus X Y) Z).
 pose proof (split_len (inter X Z) Y).
 assert (length (inter (setminus X Y) Z)=length (setminus (inter X Z) Y)).
 { apply same_len;[nd|nd|intro;sets_in;tauto]. }
 rewrite tri_flip by auto. unfold own,ov,tri;lia.
Qed.
Lemma common_bounds X Y Z : tri X Y Z<=ov X Y /\ tri X Y Z<=ov X Z.
Proof.
 split;[|unfold tri,ov;induction X as [|x X IH];[simpl;lia|];
 unfold inter in *;simpl in *;destruct (in_dec_nat x Y);simpl;destruct (in_dec_nat x Z);simpl;lia].
 unfold tri,ov;pose proof (split_len (inter X Y) Z);lia.
Qed.
Lemma join_rule F R x y z w D : Frame R x y z w -> large F R x -> large F R y ->
 edge_tail F R z w D ->
 let X:=supp F R x in let Y:=supp F R y in let j:=ov X Y in
 3<=j /\ (s F R x=10 -> (s F R y=10 -> 4<=j) /\
 (j=3 -> ov D Y=2 /\ ov D X=0) /\
 (j=4 -> ov D X+ov D Y=2 /\ tri D X Y=0) /\
 (j=5 -> 2*tri D X Y<ov D X+ov D Y)).
Proof.
 intros H A B P X Y j.
 destruct (forced_hit _ _ _ _ _ _ _ H A B P) as (i&L&I).
 destruct (forced_hit _ _ _ _ _ _ _ (frame_bacd _ _ _ _ _ H) B A P) as (k&K&J).
 assert (S: length (setminus (inter Y X) D)=length (setminus (inter X Y) D))
 by (apply same_len;[nd|nd|intro;sets_in;tauto]).
 assert (T:tri Y X D=tri X Y D) by (apply same_len;[nd|nd|intro;sets_in;tauto]).
 unfold tri in T;unfold X,Y in S,T;rewrite S,T in K;rewrite T in J.
 destruct (frame_facts _ _ _ _ _ H) as (_&_&_&_&_&N&_).
 destruct (tail_size _ _ _ _ _ (proj1 A) N P) as [ND LD].
 assert (U:tri D X Y=tri X Y D) by (apply tri_rot;nd).
 rewrite U. apply (cross_result _ _ _ _ _ (length (setminus (inter X Y) D))).
 - destruct A as (G&W&V&M);split;auto. apply singleton_bound;auto.
 - destruct B as (G&W&V&M);split;auto. apply singleton_bound;auto.
 - unfold ov;pose proof (split_len D X);lia.
 - unfold ov;pose proof (split_len D Y);lia.
 - rewrite <-U;apply common_bounds.
 - rewrite <-U;apply common_bounds.
 - pose proof (accounting D X Y ND);lia.
 - unfold j,ov,tri;rewrite split_len;auto.
 - pose proof (six_points _ _ _ A);unfold j,ov,X;pose proof (split_len (supp F R x) Y);lia.
 - apply existsb_exists;exists i;split;[apply in_seq;unfold ov,tri,X,Y;lia|apply Nat.ltb_lt,I].
 - apply existsb_exists;exists k;split;[apply in_seq;unfold ov,tri,X,Y;lia|apply Nat.ltb_lt,J].
Qed.
