Require Export EightSeeds.
Import ListNotations. Local Open Scope nat_scope.
Definition seven_choice F := exists a b c d e,circuit F a b c d e /\
 exists r,In r (skipn 5 shapes) /\ In (sides a b c d e) (orbit r).
Definition target5 a b c d e := width a b=1 /\ width b c=1 /\
 width c d=2 /\ width d e=1 /\ width e a=3.
Definition corner5 F a b c d e :=
 Regular 4 F /\ circuit F a b c d e /\ target5 a b c d e /\ ~seven_choice F.
Lemma no_low5 F a b c d e : circuit F a b c d e -> ~seven_choice F ->
 sides a b c d e<>[1;1;1;1;3].
Proof.
 intros C N H;apply N. exists a,b,c,d,e;split;auto.
 exists [1;1;1;1;3];rewrite H;split;[right;right;left;auto|left;auto].
Qed.
Lemma one_three5 F a b c d e : Regular 4 F -> circuit F a b c d e -> ~seven_choice F ->
 width b c=1 -> width c d=2 -> width d e=1 ->
 3<=width a b \/ 3<=width e a.
Proof.
 intros U C N B D E.
 destruct (proj2 (Pentagon.classify _ _ _ _ _ _ U C)) as (r&[J|[J|[J|[J|[J|J]]]]]&K).
 6:{ exfalso;apply N;exists a,b,c,d,e;split;auto. exists r;auto. }
 all: subst r;unfold sides in K;cbn [orbit rotations map seq skipn firstn rev app In] in K;
  repeat destruct K as [K|K];try contradiction;injection K;lia.
Qed.
Lemma width_sym F a b : Regular 4 F -> In a F -> In b F -> width a b=width b a.
Proof.
 intros U A B. apply ov_swap;[apply (member_size _ _ U _ A)|apply (member_size _ _ U _ B)].
Qed.
Lemma complement_le F a b R : Regular 4 F -> In a F -> Disjoint b R ->
 width a b+width a R<=4.
Proof.
 intros U I J. destruct (member_size _ _ U _ I) as [Q N].
 assert (V:incl (inter a R) (setminus a b)).
 { intros x W;apply in_inter_iff in W;apply in_setminus_iff;split;[tauto|].
   intro L;apply (J x);tauto. }
 pose proof (NoDup_incl_length (@inter_NoDup _ _ N) V).
 unfold width;pose proof (split_len a b);lia.
Qed.
Lemma full_three5 F a b c d e : corner5 F a b c d e ->
 setminus a b=inter a e /\ setminus e d=inter e a.
Proof.
 intros (U&C&(AB&BC&CD&DE&EA)&N).
 destruct (circuit_members _ _ _ _ _ _ C) as (A&B&W&D&E).
 destruct C as (_&ac&bd&ce&da&eb).
 assert (P:Disjoint b e) by auto using Disjoint_sym.
 assert (Z:Disjoint a d) by auto using Disjoint_sym.
 assert (M:width a e=3) by (rewrite (width_sym _ _ _ U A E);auto).
 assert (T:width e d=1) by (rewrite (width_sym _ _ _ U E D);auto).
 assert (EQ:forall s t r, In s F -> Disjoint t r -> width s t=1 -> width s r=3 ->
   setminus s t=inter s r).
 { intros s t r I J V O. destruct (member_size _ _ U _ I) as (L&Q).
   assert (H:incl (inter s r) (setminus s t)).
   { intros x X;apply in_inter_iff in X;apply in_setminus_iff;split;[tauto|].
     intro Y;apply (J x);tauto. }
   assert (G:SetEq (inter s r) (setminus s t)).
   { apply Subset_eq_length_SetEq;[apply inter_NoDup,Q|auto|].
     pose proof (split_len s t);unfold width in *;lia. }
   unfold setminus,inter in *. apply filter_ext_in;intros x X.
   apply eq_true_iff_eq. split;intro K.
   - assert (Y:In x (filter (fun z=>negb (memb z t)) s)) by (apply filter_In;auto).
     apply (proj2 G) in Y;apply filter_In in Y;tauto.
   - assert (Y:In x (filter (fun z=>memb z r) s)) by (apply filter_In;auto).
     apply (proj1 G) in Y;apply filter_In in Y;tauto. }
 split;apply EQ;auto.
Qed.
