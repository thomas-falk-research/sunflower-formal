(** Compact names on demand. No fixed ambient size or symmetry oracle. *)
Require Export Extend.
From Coq Require Import NArith.
Import ListNotations. Local Open Scope nat_scope.
Definition indices (D A:row) := map (fun x=>index_of x D) A.
Definition code D A := rowmask (indices D A).
Definition grow (D A:row) := D ++ setminus A D.
Definition pack D A := code (grow D A) A.
Definition longer (D E:row) := exists V,E=D++V.

Lemma more D : longer D D.
Proof. exists [];rewrite app_nil_r;auto. Qed.
Lemma further D E J : longer D E -> longer E J -> longer D J.
Proof. intros [V ->] [W ->]. exists (V++W);rewrite app_assoc;auto. Qed.
Lemma longer_in D E : longer D E -> incl D E.
Proof. intros [V ->] x I;apply in_or_app;auto. Qed.
Lemma longer_size D E : longer D E -> length D <= length E.
Proof. intros [V ->];rewrite app_length;lia. Qed.
Lemma longer_nth D E i : longer D E -> i<length D -> nth i E 0=nth i D 0.
Proof. intros [V ->]. apply app_nth1. Qed.
Lemma grow_in D A : incl A (grow D A).
Proof.
 intros x I. apply in_or_app. destruct (in_dec Nat.eq_dec x D);auto.
 right;apply in_setminus_iff;auto.
Qed.
Lemma grow_nd D A : NoDup D -> NoDup A -> NoDup (grow D A).
Proof.
 intros U V;apply nodup_app;auto using setminus_NoDup.
 intros x J K;apply in_setminus_iff in K;tauto.
Qed.
Lemma longer_grow D A : longer D (grow D A).
Proof. eexists;reflexivity. Qed.

Lemma indices_spec D A i : NoDup D -> incl A D ->
 (In i (indices D A) <-> i<length D /\ In (nth i D 0) A).
Proof.
 intros N J. unfold indices. rewrite in_map_iff. split.
 - intros (x&<-&I). rewrite nth_index_of by auto. auto using index_of_lt.
 - intros [B I]. exists (nth i D 0);split;auto using index_of_nth.
Qed.
Lemma indices_nd D A : incl A D -> NoDup A -> NoDup (indices D A).
Proof.
 intros I N. unfold indices. induction N as [|a A J N IH];[constructor|].
 cbn. constructor.
 - intro U. apply in_map_iff in U as (x&E&X).
   apply J. assert (x=a) by (rewrite <- (nth_index_of x D (I x (or_intror X))),E,nth_index_of;auto using in_eq).
   congruence.
 - apply IH. intros x X;apply I;right;auto.
Qed.
Lemma oldcode D E A : longer D E -> NoDup E -> incl A D -> code E A=code D A.
Proof.
 intros H N I. unfold code,indices. f_equal. apply map_ext_in. intros x X.
 specialize (I x X). pose proof (index_of_lt _ _ I).
 rewrite <- (index_of_nth E (index_of x D) N ltac:(pose proof (longer_size _ _ H);lia)) at 1.
 rewrite (longer_nth _ _ _ H H0),nth_index_of by auto;auto.
Qed.
Lemma compact D A i : NoDup D -> NoDup A -> i<length (grow D A) ->
 (In i (indices (grow D A) A) <-> length D<=i \/ In (nth i D 0) A).
Proof.
 intros N V B. rewrite indices_spec by auto using grow_nd,grow_in.
 destruct (lt_dec i (length D)) as [L|L].
 - rewrite (longer_nth _ _ _ (longer_grow D A) L). intuition lia.
 - assert (In (nth i (grow D A) 0) A).
   { unfold grow in *. rewrite app_nth2 by lia. rewrite app_length in B.
     assert (J:In (nth (i-length D) (setminus A D) 0) (setminus A D)) by (apply nth_In;lia).
     apply in_setminus_iff in J;tauto. }
   intuition lia.
Qed.
Lemma pack_mono D E A : longer D E -> NoDup D -> NoDup E -> NoDup A ->
 (pack D A<=pack E A)%N.
Proof.
 intros H N M V. unfold pack,code.
 set (X:=indices (grow D A) A). set (Y:=indices (grow E A) A).
 destruct (Forall_dec (fun i=>i<length (grow D A)) (fun i=>lt_dec _ _) Y) as [G|G].
 - rewrite Forall_forall in G.
   assert (I:incl Y X).
   { intros i J. pose proof (G i J) as B. apply (compact _ _ i N V B).
     destruct (le_dec (length D) i);auto. right.
     apply (indices_spec _ _ _ (grow_nd _ _ M V) (grow_in E A)) in J.
     rewrite <- (longer_nth D (grow E A) i (further _ _ _ H (longer_grow E A)) ltac:(lia));tauto. }
   assert (S:SetEq Y X).
   { apply Subset_eq_length_SetEq;auto.
     - apply indices_nd;auto using grow_in.
     - unfold Y,X,indices;rewrite !map_length;lia. }
   apply SetEq_mask in S. rewrite S;lia.
 - destruct (existsb (fun i=>length (grow D A)<=?i) Y) eqn:U.
   + apply existsb_exists in U as (i&J&B). apply Nat.leb_le in B.
     pose proof (mask_ge_pow _ _ J).
     assert (T:(rowmask X < 2^N.of_nat i)%N).
     { apply mask_lt_pow. intros j W. apply (indices_spec _ _ _ (grow_nd _ _ N V) (grow_in D A)) in W;lia. }
     lia.
   + exfalso. apply G,Forall_forall. intros i J.
     destruct (lt_dec i (length (grow D A)));auto.
     assert (existsb (fun i=>length (grow D A)<=?i) Y=true) by
        (apply existsb_exists;exists i;split;auto;apply Nat.leb_le;lia).
     congruence.
Qed.

Definition matches D (P:trace_slot) A :=
 let '(b,T):=P in
 b<=length D /\ NoDup T /\ (forall i, In i T -> i<b) /\
 (forall i, i<b -> (In i T <-> In (nth i D 0) A)).
Lemma matches_more D E P A : longer D E -> matches D P A -> matches E P A.
Proof.
 destruct P as [b T]. cbv [matches]. intros H (B&N&X&Y).
 split;[pose proof (longer_size _ _ H);lia|]. split;auto. split;auto.
 intros i L. rewrite (longer_nth _ _ _ H) by lia. auto.
Qed.

Lemma pack_offered D P A : NoDup D -> NoDup A -> length A=3 -> matches D P A ->
 In (pack D A,length (grow D A)) (offers P (length D)).
Proof.
 destruct P as [b T]. intros N V L (B&NT&BT&Tr).
 set (n:=length D). set (j:=length (setminus A D)).
 set (X:=indices (grow D A) A).
 assert (Len:length (grow D A)=n+j) by (unfold grow;rewrite app_length;auto).
 assert (NX:NoDup X) by (apply indices_nd;auto using grow_in).
 assert (LX:length X=3) by (unfold X,indices;rewrite map_length;auto).
 set (O:=filter (fun i=>(b<=?i)&&(i<?n)) X).
 assert (NO:NoDup O) by (apply NoDup_filter;auto).
 assert (OO:forall i,In i O <-> In i X /\ b<=i /\ i<n).
 { intro i. unfold O. rewrite filter_In,andb_true_iff,Nat.leb_le,Nat.ltb_lt. tauto. }
 assert (Q:forall i, In i X <-> In i (T++O++seq n j)).
 { intro i. rewrite !in_app_iff,OO,in_seq. unfold n in *.
   destruct (lt_dec i (length (grow D A))) as [J|J].
   - assert (E:In i X <-> length D<=i \/ In (nth i D 0) A) by (apply compact;auto).
     destruct (lt_dec i b) as [H|H].
     + rewrite Tr by lia. assert (~ length D<=i) by lia. assert (~ b<=i) by lia. tauto.
     + destruct (lt_dec i (length D)) as [W|W].
       * assert (~In i T) by (intro K;specialize (BT i K);lia). assert (b<=i) by lia. assert (~length D<=i) by lia. tauto.
       * assert (length D<=i /\ i<length D+j) by lia. tauto.
   - assert (~In i X) by (intro H; apply (indices_spec _ _ _ (grow_nd _ _ N V) (grow_in D A)) in H;lia).
     assert (~In i T) by (intro K;specialize (BT i K);lia). intuition lia. }
 assert (NH:NoDup (T++O++seq n j)).
 { apply nodup_app;auto.
   - apply nodup_app;auto using seq_NoDup. intros i I J. apply OO in I. apply in_seq in J;lia.
   - intros i I J. specialize (BT i I). rewrite in_app_iff,OO,in_seq in J. unfold n in *;lia. }
 assert (SZ:length (T++O++seq n j)=3).
 { rewrite <- LX. apply Nat.le_antisymm;apply NoDup_incl_length;auto;intros i J;apply Q;auto. }
 rewrite !app_length,seq_length in SZ.
 assert (I:incl O (seq b (n-b))) by (intros i J;apply in_seq;apply OO in J;lia).
 destruct (subsets_complete _ _ (seq_NoDup _ _) NO I) as (old&J&U).
 unfold offers. apply in_flat_map. exists j. split;[apply in_seq;lia|].
 apply in_map_iff. exists old. split.
 - f_equal;[apply mask_ext;intro i;unfold pack,code;fold X;rewrite (Q i),!in_app_iff,U;tauto|auto].
 - replace (3-length T-j) with (length O) by lia. exact J.
Qed.
