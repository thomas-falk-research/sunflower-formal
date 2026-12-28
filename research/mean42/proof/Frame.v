Require Export Weights.
From Sunflower Require Import LinkCharacterisation CensusDemo.
Import ListNotations. Local Open Scope nat_scope.
Definition face R T A := seteqf (inter R A) T.
Definition cell F R T := filter (face R T) F.
Definition ct F R T := length (cell F R T).
Definition pair F R a b := ct F R [a;b].
Definition high F R a := cell F R (strip a R).
Definition ht F R a := length (high F R a).
Definition Frame R a b c d := NoDup [a;b;c;d] /\ SetEq R [a;b;c;d].
Lemma frame_facts R a b c d : Frame R a b c d ->
 a<>b /\ a<>c /\ a<>d /\ b<>c /\ b<>d /\ c<>d /\
 (forall z, In z R <-> a=z \/ b=z \/ c=z \/ d=z).
Proof.
 intros [D [I J]]. inversion D as [|? ? X D1];subst. inversion D1 as [|? ? Y D2];subst.
 inversion D2 as [|? ? Z D3];subst. simpl in X,Y,Z.
 unfold Subset in I,J. simpl in I,J. do 6 (split;[intuition congruence|]). intro z; specialize (I z);specialize (J z);tauto.
Qed.
Ltac facts H := destruct (frame_facts _ _ _ _ _ H) as (?&?&?&?&?&?&?).
Lemma frame_order R a b c d x y z w :
 Frame R a b c d -> Permutation [a;b;c;d] [x;y;z;w] -> Frame R x y z w.
Proof.
 intros [N [I J]] P. split;[eapply Permutation_NoDup;eauto|]. split;intros t K.
 - eapply Permutation_in;[exact P|apply I,K].
 - apply J. eapply Permutation_in;[apply Permutation_sym,P|exact K].
Qed.
Lemma boolProp p q : (p=true <-> q=true) -> p=q.
Proof. destruct p,q;intuition discriminate. Qed.
Lemma face_spec R T A : face R T A=true <-> SetEq (inter R A) T.
Proof. apply seteqf_correct. Qed.
Lemma split_face R T A : face R T A=true <->
 Subset T R /\ containsb T A=true /\ disjointb (setminus R T) (setminus A T)=true.
Proof.
 rewrite face_spec,containsb_true_iff,disjointb_correct. split.
 - intros [H J]. split;[intros x I;apply J in I;apply in_inter_iff in I;tauto|]. split.
   + intros x I;apply J in I;apply in_inter_iff in I;tauto.
   + intros z P Q. apply in_setminus_iff in P,Q. apply (proj2 P),H,in_inter_iff;tauto.
 - intros [H [J X]]. split.
   + intros x P. apply in_inter_iff in P. destruct (memb x T) eqn:E;[apply memb_true_iff;exact E|].
     apply memb_false_iff in E. exfalso;apply (X x);apply in_setminus_iff;tauto.
   + intros x P. apply in_inter_iff. split;auto.
Qed.
Lemma mapped_partition F R T : Subset T R ->
 miss (setminus R T) (link T F) = map (fun A=>setminus A T) (cell F R T).
Proof.
 intros J. unfold miss,DisjointFrom,link,cell. induction F as [|A F IH];[auto|].
 cbn [filter]. destruct (containsb T A) eqn:G;destruct (face R T A) eqn:E.
 - apply split_face in E as (_&_&E). cbn [map filter]. rewrite E,IH;auto.
 - cbn [map filter]. destruct (disjointb (setminus R T) (setminus A T)) eqn:Q;auto.
   exfalso. apply Bool.not_true_iff_false in E. apply E,split_face;auto.
 - apply split_face in E. intuition congruence.
 - auto.
Qed.
Lemma ct_link F R T : Subset T R -> ct F R T=num (setminus R T) (link T F).
Proof. intro H. unfold ct,num. rewrite mapped_partition by assumption. rewrite map_length;auto. Qed.
Lemma single_length F R x : In x R -> ct F R [x]=s F R x.
Proof. intro I. apply ct_link. intros y [<-|[]];assumption. Qed.
Lemma pair_flip F R x y : pair F R x y=pair F R y x.
Proof.
 unfold pair,ct,cell. f_equal. apply filter_ext;intro A. apply boolProp. rewrite !face_spec.
 assert (G:SetEq [x;y] [y;x]) by (split;unfold Subset;simpl;intuition).
 split;intro E;eapply SetEq_trans;[exact E|exact G|exact E|apply SetEq_sym;exact G].
Qed.
Lemma exists_link_root F R T n : Regular 4 F -> In R F -> NoDup T -> Subset T R -> length T=n ->
 PB (4-n) (miss (setminus R T) (link T F)) \/ n>=4.
Proof.
 intros U I D J L. destruct (4-n) eqn:E;[right;lia|]. left.
 apply apart_PB;[rewrite <- E,<-L;exact (reg_link _ _ T U D)|].
 exact (@in_link_of_member T F R I J).
Qed.
Lemma pair_cap F R a b : Regular 4 F -> In R F -> In a R -> In b R -> a<>b -> pair F R a b<=3.
Proof.
 intros U I A B X. assert (J:Subset [a;b] R) by (intros z [<-|[<-|[]]];auto).
 assert (D:NoDup [a;b]) by (repeat constructor;simpl;intuition).
 unfold pair. rewrite ct_link by exact J.
 destruct (exists_link_root F R _ 2 U I D J eq_refl) as [(H&K&L&N)|];[|lia].
 exact (iota_two_by_search _ H K L N).
Qed.
Lemma ht_cap F R x : Regular 4 F -> In R F -> In x R -> ht F R x<=1.
Proof.
 intros U I A. destruct (member_size 4 _ U _ I) as [E D].
 assert (J:Subset (strip x R) R) by (intros z G;apply in_setminus_iff in G;tauto).
 assert (N:NoDup (strip x R)) by (apply setminus_NoDup;assumption).
 assert (Z:length (strip x R)=3).
 { unfold strip. rewrite length_setminus;auto. rewrite E;auto. repeat constructor;simpl;auto. intros y [<-|[]];auto. }
 change (ct F R (strip x R)<=1). rewrite ct_link by assumption.
 destruct (exists_link_root F R _ 3 U I N J Z) as [(H&K&L&_)|];[|lia].
 unfold num. set (G:=miss _ _) in *. change (Uniform 1 G) in H.
 destruct G as [|u [|v rest]];simpl;try lia.
 exfalso. assert (X:Disjoint u v).
 { apply (one_uniform_pairwise_disjoint H K);[left;auto|right;left;auto|].
   intro Q. subst v. apply SetNoDup_NoDup in K. inversion K;subst;auto using in_eq. }
 exact (L u v (in_eq _ _) (in_cons _ _ _ (in_eq _ _)) X).
Qed.
