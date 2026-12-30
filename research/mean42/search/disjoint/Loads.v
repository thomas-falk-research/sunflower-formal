Require Export NineSeeds.
Import ListNotations. Local Open Scope nat_scope.
Definition double_cell F B C :=
 if width B C=?2 then cell F B (setminus B C) else [].
Definition pay2 b c:=if width b c=?2 then 3 else 0.
Lemma double_limit F B C : Regular 4 F -> In B F -> length (double_cell F B C)<=pay2 B C.
Proof.
 intros U I. unfold double_cell,pay2. destruct (width B C=?2) eqn:E;[|auto].
 apply Nat.eqb_eq in E. destruct (member_size _ _ U _ I) as [W N].
 pose proof (split_len B C). unfold width in E.
 assert (D:NoDup (setminus B C)) by nd.
 assert (J:incl (setminus B C) B) by (intros z Z;sets_in;tauto).
 destruct (setminus B C) as [|u [|v [|t l]]];simpl in *;try lia.
 inversion D;subst. apply pair_cap;auto;[apply J;simpl;auto|apply J;simpl;auto|simpl in *;intuition].
Qed.
Lemma paid2 F B C R : Regular 4 F -> In B F -> In R F -> Disjoint C R ->
 width B C=2 -> width B R=2 -> In R (double_cell F B C).
Proof.
 intros U I J D V W. unfold double_cell;rewrite V,Nat.eqb_refl. apply cell_in;split;auto.
 destruct (member_size _ _ U _ I) as [L N].
 apply Subset_eq_length_SetEq;[nd| |pose proof (split_len B C);unfold width in *;lia].
 intros z Z;apply in_inter_iff in Z;apply in_setminus_iff;split;[tauto|intro Q;apply (D z);tauto].
Qed.
Lemma pay_or_eight F a b c d e : Regular 4 F -> length F=69 -> circuit F a b c d e ->
 eight_types F \/ (width a b=2 /\ width b c=2) \/ (width d e=2 /\ width e a=2).
Proof.
 intros U L P.
 destruct (proj2 (Pentagon.classify _ _ _ _ _ _ U P)) as (r&[J|[J|[J|[J|J]]]]&K).
 - subst r;change (In (sides a b c d e) (repeat [2;2;2;2;2] 10)) in K.
   apply repeat_spec in K;unfold sides in K;injection K;auto.
 - left;apply (lower_three _ _ _ _ _ _ U L P);subst r.
   assert (A:forallb (fun w=>memb 3 w) (orbit [1;1;3;1;3])=true) by reflexivity.
   rewrite forallb_forall in A;apply memb_true_iff,A;exact K.
 - left;apply (lower_three _ _ _ _ _ _ U L P);subst r.
   assert (A:forallb (fun w=>memb 3 w) (orbit [1;2;2;1;3])=true) by reflexivity.
   rewrite forallb_forall in A;apply memb_true_iff,A;exact K.
 - subst r;right;unfold sides in K;simpl in K.
   repeat destruct K as [K|K];try contradiction;injection K;intuition.
 - left;exists a,b,c,d,e;split;auto. split;[exists r;auto|intros R I;apply (trace _ _ _ _ _ _ _ U P I)].
Qed.
Definition common F c d:=miss c (miss d F).
Lemma common_limit F a b c d e : Regular 4 F -> length F=69 -> circuit F a b c d e ->
 eight_types F \/ length (common F c d)<= pay2 b c+pay2 d e.
Proof.
 intros U L P. destruct (circuit_members _ _ _ _ _ _ P) as (_&B&Q&D&E).
 destruct P as (I&_&bd&ce&_&eb).
 destruct (split_list (common F c d) (fun R=>~((width R b=2 /\ width b c=2) \/ (width d e=2 /\ width e R=2))))
   as [(R&V&T)|M].
 - intros R H;lia.
 - apply in_DisjointFrom in V as [V X];apply in_DisjointFrom in V as [V Y].
   assert (H:circuit F R b c d e).
   { split;[intros z [<-|K];[auto|apply I;right;auto]|auto 8 using Disjoint_sym]. }
   pose proof (pay_or_eight _ _ _ _ _ _ U L H);tauto.
 - right. assert (Z:incl (common F c d) (double_cell F b c++double_cell F e d)).
   { intros R V;specialize (M _ V).
     apply in_DisjointFrom in V as [V X];apply in_DisjointFrom in V as [V Y].
     assert (H:width R b=width b R) by (apply ov_swap;[apply (member_size _ _ U _ V)|apply (member_size _ _ U _ B)]).
     assert (K:width d e=width e d) by (apply ov_swap;[apply (member_size _ _ U _ D)|apply (member_size _ _ U _ E)]).
     apply in_app_iff;destruct (Nat.eq_dec (width b R) 2), (Nat.eq_dec (width b c) 2);
       first [left;apply (paid2 _ _ _ _ U B V X);lia|right;apply (paid2 _ _ _ _ U E V Y);lia]. }
   assert (N:NoDup (common F c d)) by (apply NoDup_filter,NoDup_filter,simple,U).
   pose proof (NoDup_incl_length N Z);rewrite app_length in H.
   pose proof (double_limit _ _ c U B). pose proof (double_limit _ _ d U E).
   assert (K:width d e=width e d) by (apply ov_swap;[apply (member_size _ _ U _ D)|apply (member_size _ _ U _ E)]).
   unfold pay2 in *;rewrite K;lia.
Qed.
