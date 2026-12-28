Require Export Cells.
Import ListNotations. Local Open Scope nat_scope.
Definition slice F R T X := exists A, In A (cell F R T) /\ SetEq (setminus A R) X.
Definition view F R x := touch (strip x R) (Lx x F).
Lemma in_strip x y A : In y (strip x A) <-> In y A /\ y<>x.
Proof. unfold strip. rewrite in_setminus_iff. simpl. intuition congruence. Qed.
Lemma inter_strip x R A : SetEq (inter (strip x R) (strip x A)) (strip x (inter R A)).
Proof.
 split;intros z I; [apply in_inter_iff in I;rewrite !in_strip in I;rewrite in_strip,in_inter_iff|
  rewrite in_strip,in_inter_iff in I;rewrite in_inter_iff,!in_strip];tauto.
Qed.
Lemma through x R T A : In x R -> In x T -> strip x T<>[] ->
 face R T A=(memb x A && negb (disjointb (strip x R) (strip x A)) &&
   face (strip x R) (strip x T) (strip x A)).
Proof.
 intros X Y N. apply boolProp.
 rewrite !andb_true_iff,!face_spec,memb_true_iff,negb_true_iff,disjointb_false_iff.
 pose proof (inter_strip x R A) as [P Q]. split.
 - intros [U V]. split.
   + split;[pose proof (V _ Y) as J;apply in_inter_iff in J;tauto|].
     destruct (strip x T) as [|z W] eqn:E;[contradiction|]. exists z.
     assert (G:In z (strip x T)) by (rewrite E;left;auto).
     apply in_strip in G. apply in_inter_iff,Q,in_strip;auto. split;[apply V|];tauto.
   + split;intros z I.
     * apply P in I. apply in_strip in I. apply in_strip. split;[apply U|];tauto.
     * apply Q,in_strip. apply in_strip in I. split;[apply V|];tauto.
 - intros [[I _] [U V]]. split;intros z G;destruct (Nat.eq_dec z x) as [->|D];auto.
   + assert (W:In z (strip x T)) by (apply U,Q,in_strip;auto). apply in_strip in W;tauto.
   + apply in_inter_iff;auto.
   + assert (W:In z (strip x (inter R A))) by (apply P,V,in_strip;auto). apply in_strip in W;tauto.
Qed.
Lemma pull_cell F R T x : In x R -> In x T -> strip x T<>[] ->
 cell (view F R x) (strip x R) (strip x T) = map (strip x) (cell F R T).
Proof.
 intros X Y D. unfold view. rewrite Lx_eq. unfold cell,touch,Meeting,starF.
 induction F as [|A F IH];[auto|]. cbn [filter]. rewrite (through x R T A X Y D).
 destruct (memb x A);[|exact IH]. cbn [map filter andb].
 destruct (negb (disjointb (strip x R) (strip x A)));[|exact IH].
 cbn [filter andb]. rewrite IH. destruct (face (strip x R) (strip x T) (strip x A));auto.
Qed.
Lemma peel x A R : In x R -> setminus (strip x A) (strip x R)=setminus A R.
Proof.
 intro I. unfold strip,setminus.
 rewrite filter_filter_comm. apply filter_ext. intro y.
 destruct (Nat.eq_dec y x) as [->|D].
 - rewrite (proj2 (memb_true_iff _ _) I).
   assert (memb x [x]=true) by (apply memb_true_iff;left;auto). rewrite H,andb_false_r;auto.
 - assert (memb y [x]=false) by (apply memb_false_iff;simpl;intuition).
   assert (memb y (strip x R)=memb y R).
   { apply boolProp. rewrite !memb_true_iff,in_strip;tauto. }
   rewrite H,andb_true_r. f_equal. exact H0.
Qed.
Definition chart F R a D (h:nat->nat) Y :=
 forall T J, In a T -> strip a T<>[] -> SetEq (rmap h (strip a T)) J ->
 ct D Y J=ct F R T /\
 (ct F R T<=1 -> SetEq (ink D Y J) (rmap h (ink F R T))) /\
 (forall W, slice D Y J W -> exists U, slice F R T U /\ SetEq (rmap h U) W).
Lemma diff_same A A' B B' : SetEq A A' -> SetEq B B' ->
 SetEq (setminus A B) (setminus A' B').
Proof.
 intros [U V] [X Y]. split;intros z I;apply in_setminus_iff in I;apply in_setminus_iff;split;auto;
 unfold Subset in *;firstorder.
Qed.
Lemma mk_chart F R a D g h Y : In a R -> Distinct (view F R a) -> Distinct D ->
 (forall x:nat,g(h x)=x) -> SetEq (rmap h (strip a R)) Y ->
 SubFamilySetEq (rmapF h (view F R a)) D -> SubFamilySetEq D (rmapF h (view F R a)) ->
 chart F R a D h Y.
Proof.
 intros I X Z HG E A B T J AT N EJ.
 destruct (congr_ct _ _ _ _ _ _ (rmapF_Distinct h g HG _ X) Z A B E EJ) as [C K].
 unfold ct in C,K. rewrite (rcell h g HG),rmapF_length,(pull_cell _ _ _ _ I AT N),map_length in C,K.
 split;[symmetry;exact C|]. split.
 - intro H. apply SetEq_sym. specialize (K H). rewrite (rink h g HG) in K.
   unfold ink in *. rewrite (pull_cell _ _ _ _ I AT N) in K.
   destruct (cell F R T) as [|V L];[exact K|]. cbn [map hd] in K. rewrite peel in K by assumption. exact K.
 - intros W (P&L&M). apply cell_in in L as [L G].
   destruct (B P L) as [Q [Q1 Q2]].
   assert (Q3:In Q (cell (rmapF h (view F R a)) (rmap h (strip a R)) (rmap h (strip a T)))).
   { apply cell_in. split;auto. eapply SetEq_trans;[exact (inter_SetEq_compat _ _ _ _ E (SetEq_sym Q2))|].
     eapply SetEq_trans;[exact G|apply SetEq_sym;exact EJ]. }
   rewrite (rcell h g HG),(pull_cell _ _ _ _ I AT N) in Q3. unfold rmapF in Q3.
   apply in_map_iff in Q3 as (S&<-&Q3). apply in_map_iff in Q3 as (S0&<-&Q3).
   exists (setminus S0 R). split;[exists S0;split;auto;apply SetEq_refl|].
   rewrite <- (peel a S0 R I), <- (rdiff h g HG).
   eapply SetEq_trans;[|exact M]. apply diff_same;[apply SetEq_sym;assumption|assumption].
Qed.
