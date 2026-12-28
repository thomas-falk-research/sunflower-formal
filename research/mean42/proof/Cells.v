Require Export Book.
Import ListNotations. Local Open Scope nat_scope.
Definition ink H R T := hd [] (map (fun P=>setminus P R) (cell H R T)).
Definition tone F R x := ink F R (strip x R).
Lemma cell_in F R T A : In A (cell F R T) <-> In A F /\ SetEq (inter R A) T.
Proof. unfold cell. rewrite filter_In,face_spec;tauto. Qed.
Lemma full_ct F R : Regular 4 F -> In R F -> ct F R R=1.
Proof.
 intros H I. destruct (member_size _ _ H R I) as [L N].
 assert (J:In R (cell F R R)).
 { apply cell_in. split;[assumption|split;intros z Q; [apply in_inter_iff in Q|apply in_inter_iff];tauto]. }
 assert (S:forall A,In A (cell F R R) -> R=A).
 { intros A P. apply cell_in in P as [P [_ T]].
   apply (@SetNoDup_setEq_eq F R A (proj1 (proj2 H)) I P).
   apply Subset_eq_length_SetEq;[exact N| |destruct (member_size _ _ H A P);lia].
   intros z Q;apply T in Q;apply in_inter_iff in Q;tauto. }
 assert (N1:NoDup (cell F R R)) by (apply NoDup_filter,SetNoDup_NoDup,H).
 unfold ct. destruct (cell F R R) as [|A [|B M]];try contradiction;auto.
 specialize (S A (in_eq _ _)) as T. specialize (S B (in_cons _ _ _ (in_eq _ _))).
 subst. inversion N1;subst;exfalso;auto using in_eq.
Qed.
Lemma k_count F R a b c d : Regular 4 F -> In R F -> Frame R a b c d ->
 k F R a=1+pair F R a b+pair F R a c+pair F R a d+ht F R b+ht F R c+ht F R d.
Proof.
 intros U I D. pose proof (proj2 (expand R a b c d D F)) as J.
 destruct (frame_facts _ _ _ _ _ D) as (_&_&_&_&_&_&P).
 rewrite (full_ct F R U I),single_length in J by (apply P;auto).
 pose proof (dec_sum (strip a R) (Lx a F)) as N.
 change (s F R a + k F R a=length (Lx a F)) in N.
 rewrite (Lx_eq a F),map_length in N. lia.
Qed.
Lemma face_parts R T A : SetEq (inter R A) T ->
 Subset T R /\ Subset T A /\ (forall z, In z R -> (In z A <-> In z T)).
Proof.
 intros [I J]. split;[intros x K;apply J in K;apply in_inter_iff in K;tauto|].
 split;[intros x K;apply J in K;apply in_inter_iff in K;tauto|].
 intros z H. split;[intro Q;apply I,in_inter_iff;tauto|intro Q;apply J in Q;apply in_inter_iff in Q;tauto].
Qed.
Lemma ext_len F R T A : Regular 4 F -> In A (cell F R T) -> NoDup T ->
 length (setminus A R)=4-length T.
Proof.
 intros U J D. apply cell_in in J as [I Q]. destruct (member_size _ _ U _ I) as [V N].
 destruct (face_parts _ _ _ Q) as [R1 [A1 X]].
 assert (S:setminus A R=setminus A T).
 { unfold setminus. apply filter_ext_in. intros x K. f_equal. apply boolProp.
   rewrite !memb_true_iff. split;auto. intro Y. apply (proj1 Q),in_inter_iff;tauto. }
 rewrite S,length_setminus;auto.
Qed.
Lemma strip_info R x : NoDup R -> In x R -> NoDup (strip x R) /\ length (strip x R)=length R-1.
Proof.
 intros N I. unfold strip. split;[apply setminus_NoDup;auto|].
 apply length_setminus;[auto|repeat constructor;simpl;auto|intros z [<-|[]];auto].
Qed.
Lemma high_len F R x A : Regular 4 F -> In R F -> In x R -> In A (high F R x) ->
 length (setminus A R)=1.
Proof.
 intros H I J K. destruct (member_size _ _ H _ I) as [V N].
 destruct (strip_info R x N J) as [D L].
 rewrite (ext_len _ _ _ _ H K D),L,V;auto.
Qed.
Lemma ink_unique H R T A : ct H R T<=1 -> In A (cell H R T) -> ink H R T=setminus A R.
Proof.
 unfold ct,ink. destruct (cell H R T) as [|X [|B L]]; simpl;try lia;try contradiction.
 intros _ [->|[]];auto.
Qed.
Lemma high_tone F R x A : Regular 4 F -> In R F -> In x R -> In A (high F R x) ->
 tone F R x=setminus A R.
Proof. intros U I J. apply ink_unique. apply (ht_cap F R x U I J). Qed.
Lemma tone_size F R x : Regular 4 F -> In R F -> In x R -> length (tone F R x)=ht F R x.
Proof.
 intros H I J. pose proof (ht_cap _ _ _ H I J) as N.
 destruct (high F R x) as [|A L] eqn:E.
 - unfold tone,ink,ht,high. unfold high in E. rewrite E. auto.
 - assert (M:In A (high F R x)) by (rewrite E;left;auto).
   rewrite (high_tone _ _ _ _ H I J M),(high_len _ _ _ _ H I J M).
   unfold ht in *. rewrite E in *. simpl in *. lia.
Qed.
Lemma tone_row F R x q : Regular 4 F -> In R F -> In x R -> tone F R x=[q] ->
 ~In q R /\ exists A, In A (high F R x) /\ In q A.
Proof.
 intros H I J E. pose proof (tone_size _ _ _ H I J) as V.
 rewrite E in V. unfold ht in V. destruct (high F R x) as [|A L] eqn:K;[discriminate|].
 assert (M:In A (high F R x)) by (rewrite K;left;auto).
 rewrite (high_tone _ _ _ _ H I J M) in E.
 assert (W:In q (setminus A R)) by (rewrite E;left;auto).
 apply in_setminus_iff in W. split;[tauto|exists A;split;[left;auto|tauto]].
Qed.
Lemma congr_ct D E R R' T T' : Distinct D -> Distinct E ->
 SubFamilySetEq D E -> SubFamilySetEq E D ->
 SetEq R R' -> SetEq T T' -> ct D R T=ct E R' T' /\
 (ct D R T<=1 -> SetEq (ink D R T) (ink E R' T')).
Proof.
 intros U V X Y G J.
 assert (Z: forall D E R R' T T', SubFamilySetEq D E -> SetEq R R' -> SetEq T T' ->
  SubFamilySetEq (cell D R T) (cell E R' T')).
 { intros P Q W W' A A' H K L B I. apply cell_in in I as [I M].
   destruct (H _ I) as [C [CC CE]]. exists C;split;[apply cell_in;split;auto|auto].
   eapply SetEq_trans;[apply SetEq_sym;exact (inter_SetEq_compat _ _ _ _ K CE)|].
   eapply SetEq_trans;eauto. }
 pose proof (Z _ _ _ _ _ _ X G J) as P. pose proof (Z _ _ _ _ _ _ Y (SetEq_sym G) (SetEq_sym J)) as Q.
 assert (L:ct D R T=ct E R' T').
 { apply length_SetEq_families;auto;apply SetNoDup_filter;auto. }
 split;auto. intro W.
 destruct (cell D R T) as [|A B] eqn:C.
 - unfold ct in L. rewrite C in L. symmetry in L. apply length_zero_iff_nil in L.
   unfold ink. rewrite C,L. apply SetEq_refl.
 - destruct (P A (in_eq _ _)) as (A'&I&N).
   rewrite (ink_unique _ _ _ A W ltac:(rewrite C;left;auto)), (ink_unique E R' T' A' ltac:(lia) I).
   split;intros x V1;apply in_setminus_iff in V1;apply in_setminus_iff;
     unfold SetEq,Subset in G,N;firstorder.
Qed.
Lemma rcell g h (I:forall z:nat,h(g z)=z) F R T :
 cell (rmapF g F) (rmap g R) (rmap g T)=rmapF g (cell F R T).
Proof.
 unfold cell,rmapF. induction F as [|A F IH];[auto|]. cbn [map filter].
 assert (E:face (rmap g R) (rmap g T) (rmap g A)=face R T A).
 { apply boolProp. rewrite !face_spec, <- (rmap_SetEq_iff g h I (inter R A) T).
   pose proof (rmap_inter g h I R A) as G.
   split;intro X;eapply SetEq_trans;[apply SetEq_sym;exact G|exact X|exact G|exact X]. }
 rewrite E,IH. destruct (face R T A);auto.
Qed.
Lemma rdiff g h (I:forall z:nat,h(g z)=z) P Q :
 setminus (rmap g P) (rmap g Q)=rmap g (setminus P Q).
Proof.
 unfold setminus,rmap. induction P as [|z P IH];[auto|]. cbn [map filter].
 assert (E:memb (g z) (map g Q)=memb z Q).
 { apply boolProp. rewrite !memb_true_iff. split;[|apply in_map].
   intro X. apply in_map_iff in X as (y&D&K). apply (relabel_inj g h I) in D;subst;auto. }
 rewrite E,IH. destruct (negb (memb z Q));auto.
Qed.
Lemma rink g h (I:forall z:nat,h(g z)=z) F R T :
 ink (rmapF g F) (rmap g R) (rmap g T)=rmap g (ink F R T).
Proof.
 unfold ink. rewrite (rcell g h I). destruct (cell F R T) as [|A Q];[reflexivity|].
 cbn [rmapF map hd]. apply (rdiff g h I).
Qed.
