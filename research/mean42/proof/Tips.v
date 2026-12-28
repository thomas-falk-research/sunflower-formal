Require Export Colors.
Import ListNotations. Local Open Scope nat_scope.
Definition petal F R a b q r := slice F R [a;b] [q;r].
Definition Six F R a b c d q r t :=
 petal F R a b q r /\ petal F R a b q t /\
 petal F R a c q r /\ petal F R a c r t /\
 petal F R a d q t /\ petal F R a d r t.
Lemma unroll h g (X:forall z:nat,g (h z)=z) (B:row) V :
 SetEq (rmap h B) V -> SetEq B (rmap g V).
Proof.
 intro P. pose proof (SetEq_map g _ _ P) as T. rewrite (rmap_left_inverse h g X) in T. exact T.
Qed.
Lemma pull_petal F R a b q r D g h Y :
 a<>b -> (forall x:nat,g(h x)=x) -> chart F R a D h Y ->
 connects D Y (h b) [q;r]=true -> petal F R a b (g q) (g r).
Proof.
 intros E X T Q. apply connects_spec in Q.
 destruct (proj2 (from_pair _ _ _ _ _ _ _ E T) _ Q) as (W&(A&I&U)&M).
 exists A. split;auto. eapply SetEq_trans;[exact U|exact (unroll h g X W _ M)].
Qed.
Lemma ink_hd u q : SetEq u [q] -> exists t, u=q::t.
Proof.
 intros [H J]. destruct u as [|a t];[specialize (J q (in_eq _ _));contradiction|].
 destruct (H a (in_eq _ _)) as [E|[]]. subst; eauto.
Qed.
Lemma tips_to_six F R a b c d q r t D g h Y :
 Frame R a b c d -> (forall z:nat,g(h z)=z) ->
 chart F R a D h Y -> tips D Y (h b) (h c) (h d) q (h r) (h t) =true ->
 Six F R a b c d (g q) r t.
Proof.
 intros H X C Q. frame_split H. unfold tips in Q. rewrite !andb_true_iff in Q.
 destruct Q as [[[[[[_ E1] E2] E3] E4] E5] E6].
 assert (P:forall x u v, a<>x -> connects D Y (h x) [u;h v]=true ->
    petal F R a x (g u) v).
 { intros x u v N W. pose proof (pull_petal _ _ _ _ _ _ _ g _ _ N X C W) as B. rewrite X in B. exact B. }
 pose proof (P c (h r) t ltac:(congruence) E4) as K.
 pose proof (P d (h r) t ltac:(congruence) E6) as L. rewrite X in K,L.
 unfold Six. split;[apply P;auto|]. split;[apply P;auto|]. split;[apply P;auto|].
 split;[exact K|]. split;[apply P;auto|exact L].
Qed.
Lemma make_six F R a b c d r t : Regular 4 F -> In R F -> Frame R a b c d ->
 marked F R a=true ->
 pair F R a b=2 -> pair F R a c=2 -> pair F R a d=2 ->
 tone F R c=[r] -> tone F R d=[t] ->
 exists u,Six F R a b c d u r t.
Proof.
 intros U I H M X P Q A B. destruct (rep_at _ _ _ _ _ _ U I H M) as (D&g&h&Z&Z'&N&C&L).
 frame_split H.
 pose proof (from_tone _ _ _ _ _ _ _ _ _ U I (frame_acbd _ _ _ _ _ H) C) as B2.
 pose proof (from_tone _ _ _ _ _ _ _ _ _ U I (frame_adbc _ _ _ _ _ H) C) as B3.
 rewrite A in B2. rewrite B in B3.
 destruct (ink_hd _ (h r) B2) as [u E1]. destruct (ink_hd _ (h t) B3) as [v E2].
 unfold inspect in L. cbv zeta in L. apply andb_true_iff in L as [_ L]. unfold shape in L.
 assert (S:9<=length D).
 { rewrite N,(k_count _ _ _ _ _ _ U I H), X,P,Q.
   rewrite <- (tone_size F R c U I ltac:(apply inside;auto)),<- (tone_size F R d U I ltac:(apply inside;auto)),A,B.
   cbn [length]. lia. }
 apply Nat.leb_le in S.
 rewrite S,(proj1 (from_pair F R a b _ _ _ ltac:(congruence) C)),
   (proj1 (from_pair F R a c _ _ _ ltac:(congruence) C)),
   (proj1 (from_pair F R a d _ _ _ ltac:(congruence) C)), X,P,Q,E1,E2 in L.
 cbn [Nat.eqb andb] in L. apply existsb_exists in L as (q&_&G).
 exists (g q). exact (tips_to_six _ _ _ _ _ _ _ _ _ _ _ _ _ H Z C G).
Qed.
Lemma petal_flip F R a b q r : petal F R a b q r -> petal F R b a q r.
Proof.
 intros (A&I&Q). exists A. split;auto. apply cell_in in I as [J G].
 apply cell_in;split;auto. eapply SetEq_trans;[exact G|split;unfold Subset;simpl;intuition].
Qed.
Lemma unique_tip F R a b c d q r u :
 Regular 4 F -> In R F -> Frame R a b c d -> marked F R a=true ->
 tone F R b=[q] -> q<>r -> petal F R a b u r -> q=u.
Proof.
 intros U I H M W N (A&J&G). pose proof (force _ _ _ _ _ _ _ U I H M W A J) as A1.
 frame_split H. pose proof (proj1 (tone_row F R b q U I ltac:(apply inside;auto) W)) as Z.
 assert (Q:In q (setminus A R)) by (apply in_setminus_iff;auto).
 specialize (proj1 G _ Q) as K. simpl in K;intuition congruence.
Qed.
Print Assumptions make_six.
