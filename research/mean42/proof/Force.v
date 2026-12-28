Require Export Atlas.
Import ListNotations. Local Open Scope nat_scope.
Lemma pigment_n F R x : Regular 4 F -> In R F -> In x R ->
 occupied (pigment F R x)=ht F R x.
Proof.
 intros U I J. pose proof (tone_size F R x U I J) as E. pose proof (ht_cap F R x U I J) as N.
 unfold pigment,occupied. rewrite <- E in *. destruct (tone F R x) as [|q [|v T]];[reflexivity| |simpl in N;lia].
 assert (P:N.eqb (rowmask [q]) 0=false).
 { apply N.eqb_neq. change (rowmask [q]<>rowmask []). rewrite <- SetEq_mask. intros [G _]. exact (G q (in_eq _ _)). }
 unfold ne0. rewrite P;reflexivity.
Qed.
Lemma alive F R x : Regular 4 F -> In R F -> In x R ->
 ne0 (pigment F R x)=true -> exists q, tone F R x=[q] /\ ~In q R.
Proof.
 intros U I J E. pose proof (tone_size F R x U I J) as T. pose proof (ht_cap F R x U I J) as K.
 assert (L:length (tone F R x)=1) by (rewrite T,<- (pigment_n F R x U I J); unfold occupied;rewrite E;reflexivity).
 destruct (tone F R x) as [|q [|t P]] eqn:W;try discriminate.
 exists q;split;auto. exact (proj1 (tone_row F R x q U I J W)).
Qed.
Lemma tone_eq F R x y q : Regular 4 F -> In R F -> In y R ->
 tone F R x=[q] -> N.eqb (pigment F R x) (pigment F R y)=true -> tone F R y=[q].
Proof.
 intros U I J W. unfold pigment. rewrite N.eqb_eq,<-SetEq_mask,W. intros [H _].
 pose proof (tone_size F R y U I J) as V. pose proof (ht_cap F R y U I J) as K.
 specialize (H q (in_eq _ _)). destruct (tone F R y) as [|u [|v T]];simpl in *;[contradiction| |lia].
 destruct H as [->|[]];auto.
Qed.
Lemma diff_tone F R x y q r : tone F R x=[q] -> tone F R y=[r] ->
 N.eqb (pigment F R x) (pigment F R y)=false -> q<>r.
Proof. unfold pigment. intros X Y E H. subst. rewrite X,Y,N.eqb_refl in E;discriminate. Qed.
Lemma raised F R x A : In A (high F R x) ->
 In A F /\ (forall y,In y R -> (In y A <-> y<>x)).
Proof.
 intros J. apply cell_in in J as [I G]. split;auto. intros y Q.
 rewrite (proj2 (proj2 (face_parts _ _ _ G)) y Q),in_strip;tauto.
Qed.
Lemma double F R a b A : In A (cell F R [a;b]) ->
 In A F /\ In a A /\ In b A /\ (forall y,In y R -> In y A -> y=a \/ y=b).
Proof.
 intros J. apply cell_in in J as [I G]. destruct (face_parts _ _ _ G) as [_ [V W]].
 split;auto. split;[apply V;left;auto|]. split;[apply V;right;left;auto|].
 intros y J K. apply (W _ J) in K. simpl in K. intuition congruence.
Qed.
Lemma in_view F R a b A : In A F -> In a A -> In b A -> In b R -> a<>b ->
 In (strip a A) (view F R a).
Proof.
 intros I J K P Q. apply in_Meeting. split;[apply link_in;auto|].
 intros D. apply (D b);apply in_strip;split;auto.
Qed.
Lemma force F R a b c d q : Regular 4 F -> In R F -> Frame R a b c d ->
 marked F R a=true -> tone F R b=[q] ->
 forall A,In A (cell F R [a;b]) -> In q A.
Proof.
 intros U I H M W A P. frame_split H.
 assert (J:In a R) by (apply inside;auto).
 destruct (tone_row F R b q U I ltac:(apply inside;auto) W) as [_ (B&Q&QB)].
 destruct (raised _ _ _ _ Q) as [B1 B2]. destruct (double _ _ _ _ _ P) as (A1&A2&A3&A4).
 destruct ((proj2 (proj2 (local_link F R a U I J))) M) as (_&_&L&_).
 assert (X:In (strip a A) (view F R a)) by (eapply (in_view F R a b);auto;apply inside;auto).
 assert (Y:In (strip a B) (view F R a)).
 { apply (in_view F R a c);auto;[apply B2|apply B2|];try apply inside;auto;congruence. }
 assert (V:disjointb (strip a A) (strip a B)=false).
 { apply Bool.not_true_iff_false. rewrite disjointb_correct. exact (L _ _ X Y). }
 apply disjointb_false_iff in V as (t&D&E). apply in_strip in D,E.
 assert (Z:~In t R).
 { intro T. destruct (A4 t T (proj1 D)) as [G|G];[tauto|]. 
   apply (proj1 (B2 t T) (proj1 E));auto. }
 assert (T:In t (setminus B R)) by (apply in_setminus_iff;tauto).
 rewrite <- (high_tone F R b B U I ltac:(apply inside;auto) Q),W in T.
 destruct T as [->|[]];tauto.
Qed.
Lemma uniq_four F A B S : Regular 4 F -> In A F -> In B F -> length S=4 ->
 NoDup S -> Subset S A -> Subset S B -> A=B.
Proof.
 intros U J K N D X Y. apply (@SetNoDup_setEq_eq _ _ _ (proj1 (proj2 U)) J K).
 eapply SetEq_trans;[apply SetEq_sym;apply (Subset_eq_length_SetEq _ _ D X)|apply (Subset_eq_length_SetEq _ _ D Y)];
 rewrite N; [rewrite (proj1 (member_size _ _ U _ J))|rewrite (proj1 (member_size _ _ U _ K))];auto.
Qed.
