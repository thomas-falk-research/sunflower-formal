(** Project the triple picked on the first side onto the common points
    outside D. A second application with zero hits would force a sunflower. *)
Require Export Petals.
Import ListNotations. Local Open Scope nat_scope.

Ltac sets_in := repeat rewrite ?in_inter_iff,?in_setminus_iff,?in_app_iff in *.
Lemma forced_hit F R x y z w D :
 Frame R x y z w -> large F R x -> large F R y -> edge_tail F R z w D ->
 let X:=supp F R x in let Y:=supp F R y in
 let h:=length (setminus (inter X Y) D) in
 let C:=inter (inter X Y) D in
 exists t, t<=few (s F R x) (length (inter D X)) (length C) h /\
 0<few (s F R y) (length (inter D Y)) (length C) t.
Proof.
 intros H L M P X Y h C. set (S:=setminus (inter X Y) D).
 destruct (frame_facts _ _ _ _ _ H) as (N&N1&N2&N3&N4&N5&_).
 pose proof (proj1 L) as U. destruct (tail_size _ _ _ _ _ U N5 P) as [ND LD].
 assert (NS:NoDup S) by (apply setminus_NoDup,inter_NoDup,points_NoDup).
 assert (NC:NoDup C) by (apply inter_NoDup,inter_NoDup,points_NoDup).
 assert (lim:forall W,length (inter D W)<=2) by (intro W;pose proof (split_len D W);lia).
 destruct (few_hit F R x (inter D X) C S L (inter_NoDup _ ND)
  ltac:(intros u J;apply in_inter_iff in J;tauto) (lim X) NC
  ltac:(intros u J;unfold C in J;sets_in;tauto)
  NS ltac:(intros u J;unfold S in J;sets_in;tauto)
  ltac:(intros u J K;unfold S in J;sets_in;tauto)) as (A&AA&AC&AB).
 exists (length (inter S A));split;auto.
 destruct (few_hit F R y (inter D Y) C (inter S A) M (inter_NoDup _ ND)
  ltac:(intros u J;apply in_inter_iff in J;tauto) (lim Y) NC
  ltac:(intros u J;unfold C in J;sets_in;tauto)
  (inter_NoDup _ NS) ltac:(intros u J;unfold S in J;sets_in;tauto)
  ltac:(intros u J K;unfold S in J;sets_in;tauto)) as (B&BB&BC&BA).
 destruct (inter (inter S A) B) as [|p ps] eqn:W;[|simpl in BA;lia].
 exfalso. destruct L as (_&_&I&_);destruct M as (_&_&J&_).
 destruct P as (E&Q&<-). apply cell_in in Q as [Q [T _]].
 assert (XA:incl A X) by (apply support_in,AA).
 assert (YB:incl B Y) by (apply support_in,BB).
 rewrite equiv in AC,BC.
 apply (collision _ _ _ _ _ _ _ (setminus E R) C U I J N AA BB Q).
 - intro K;specialize (T x ltac:(apply in_inter_iff;auto));simpl in T;intuition congruence.
 - intro K;specialize (T y ltac:(apply in_inter_iff;auto));simpl in T;intuition congruence.
 - intros u K V;apply in_setminus_iff in V;tauto.
 - intros u K;rewrite in_setminus_iff;tauto.
 - apply equiv;intro u. assert (V:~In u (inter (inter S A) B)) by (rewrite W;auto).
   specialize (AC u);specialize (BC u);specialize (XA u);specialize (YB u).
   unfold S in V;destruct (in_dec Nat.eq_dec u (setminus E R));sets_in;tauto.
 - apply equiv;intro u;specialize (AC u);specialize (XA u);sets_in;tauto.
 - apply equiv;intro u;specialize (BC u);specialize (YB u);sets_in;tauto.
Qed.

Definition can_hit n m r t c h :=
 existsb (fun i=>0<?few m t c i) (seq 0 (S (few n r c h))).
Definition test_cross n m r t c h :=
 let j:=c+h in
 if (c<=?r)&&(c<=?t)&&(r+t<=?2+c)&&(j<=?6)&&
    can_hit n m r t c h && can_hit m n t r c h then
 (3<=?j) && (if n=?10 then
   (if m=?10 then (4<=?j) else true) &&
   (if j=?3 then (t=?2)&&(r=?0) else true) &&
   (if j=?4 then (r+t=?2)&&(c=?0) else true) &&
   (if j=?5 then (2*c<?r+t) else true)
 else true)
 else true.
Definition crossings := forallb (fun n=>forallb (fun m=>forallb (fun r=>forallb (fun t=>
 forallb (fun c=>forallb (test_cross n m r t c) (seq 0 7)) (seq 0 3))
 (seq 0 3)) (seq 0 3)) (seq 9 2)) (seq 9 2).
Lemma cross_table : crossings=true.
Proof. exact (eq_refl true <: crossings=true). Qed.
Lemma cross_result n m r t c h j : 9<=n<=10 -> 9<=m<=10 -> r<=2 -> t<=2 ->
 c<=r -> c<=t -> r+t<=2+c -> j=c+h -> j<=6 ->
 can_hit n m r t c h=true -> can_hit m n t r c h=true ->
 3<=j /\ (n=10 -> (m=10 -> 4<=j) /\ (j=3 -> t=2 /\ r=0) /\
 (j=4 -> r+t=2 /\ c=0) /\ (j=5 -> 2*c<r+t)).
Proof.
 intros N M R T C D B E J U V. pose proof cross_table as H;unfold crossings in H.
 rewrite forallb_forall in H;specialize (H n ltac:(apply in_seq;lia)).
 rewrite forallb_forall in H;specialize (H m ltac:(apply in_seq;lia)).
 rewrite forallb_forall in H;specialize (H r ltac:(apply in_seq;lia)).
 rewrite forallb_forall in H;specialize (H t ltac:(apply in_seq;lia)).
 rewrite forallb_forall in H;specialize (H c ltac:(apply in_seq;lia)).
 rewrite forallb_forall in H;specialize (H h ltac:(apply in_seq;lia)).
 unfold test_cross in H;cbv zeta in H;rewrite <- E in H.
 apply Nat.leb_le in C,D,B,J. rewrite C,D,B,J,U,V in H;cbn [andb] in H.
 rewrite andb_true_iff,Nat.leb_le in H. split;[tauto|]. intros ->.
 destruct H as [_ H];rewrite Nat.eqb_refl,!andb_true_iff in H.
 destruct H as (((H1&H2)&H3)&H4). split;[|split;[|split]];intro Q;apply Nat.eqb_eq in Q;
 [rewrite Q in H1;apply Nat.leb_le,H1|
  rewrite Q,andb_true_iff,!Nat.eqb_eq in H2;tauto|
  rewrite Q,andb_true_iff,!Nat.eqb_eq in H3;tauto|
  rewrite Q in H4;apply Nat.ltb_lt,H4].
Qed.
