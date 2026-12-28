(** A row consistency obstruction for assembling independently optimal links. *)
Require Export Bounds.
Import ListNotations. Local Open Scope nat_scope.
Lemma edge_force F R a b c d q : Regular 4 F -> In R F -> Frame R a b c d ->
 Intersecting (view F R a) -> tone F R b=[q] ->
 forall A,In A (cell F R [a;b]) -> In q A.
Proof.
 intros U I H M W A P. frame_split H.
 assert (J:In a R) by (apply inside;auto).
 destruct (tone_row F R b q U I ltac:(apply inside;auto) W) as [_ (B&Q&QB)].
 destruct (raised _ _ _ _ Q) as [B1 B2]. destruct (double _ _ _ _ _ P) as (A1&A2&A3&A4).

 assert (X:In (strip a A) (view F R a)) by (eapply (in_view F R a b);auto;apply inside;auto).
 assert (Y:In (strip a B) (view F R a)).
 { apply (in_view F R a c);auto;[apply B2|apply B2|];try apply inside;auto;congruence. }
 assert (V:disjointb (strip a A) (strip a B)=false).
 { apply Bool.not_true_iff_false. rewrite disjointb_correct. exact (M _ _ X Y). }
 apply disjointb_false_iff in V as (t&D&E). apply in_strip in D,E.
 assert (Z:~In t R).
 { intro T. destruct (A4 t T (proj1 D)) as [G|G];[tauto|]. 
   apply (proj1 (B2 t T) (proj1 E));auto. }
 assert (T:In t (setminus B R)) by (apply in_setminus_iff;tauto).
 rewrite <- (high_tone F R b B U I ltac:(apply inside;auto) Q),W in T.
 destruct T as [->|[]];tauto.
Qed.

Definition occupied_at F R x := ne0 (pigment F R x).
Definition coherent F R :=
  (forall x, In x R -> Intersecting (view F R x)) /\
  (forall x y, In x R -> In y R -> x<>y ->
    occupied_at F R x=true -> occupied_at F R y=true ->
    N.eqb (pigment F R x) (pigment F R y)=false).
Lemma shared_limit F R a b c d : Regular 4 F -> In R F -> Frame R a b c d ->
 coherent F R -> (forall x,In x R -> occupied_at F R x=true) -> pair F R a b<=1.
Proof.
 intros U I H [V QJ] All. frame_split H.
 assert (A:In a R) by (apply inside;auto). assert (B:In b R) by (apply inside;auto).
 pose proof (V _ A) as M. pose proof (V _ B) as N.
 pose proof (QJ b a B A ltac:(congruence) (All _ B) (All _ A)) as Z.
 destruct (alive _ _ _ U I B (All _ B)) as (q&Q&Q0).
 destruct (alive _ _ _ U I A (All _ A)) as (r&T&T0).
 assert (W:q<>r) by exact (diff_tone _ _ _ _ _ _ Q T Z).
 assert (J:forall S,In S (cell F R [a;b]) -> In S F /\ Subset [a;b;q;r] S).
 { intros S L. destruct (double _ _ _ _ _ L) as (L1&L2&L3&_).
   assert (L4:=edge_force _ _ _ _ _ _ _ U I H M Q S L).
   assert (L5:In r S).
   { apply (edge_force _ _ _ _ _ _ _ U I (frame_bacd _ _ _ _ _ H) N T S).
     apply cell_in in L as [L G]. apply cell_in. split;auto.
     eapply SetEq_trans;[exact G|split;unfold Subset;simpl;intuition]. }
   split;auto. intros v [<-|[<-|[<-|[<-|[]]]]];auto. }
 assert (NN:NoDup [a;b;q;r]) by (repeat constructor;simpl;intuition congruence).
 assert (D:NoDup (cell F R [a;b])) by (apply NoDup_filter,SetNoDup_NoDup,U).
 unfold pair,ct. destruct (cell F R [a;b]) as [|S [|P L]];simpl;try lia.
 destruct (J S (in_eq _ _)) as [A1 A2]. destruct (J P (in_cons _ _ _ (in_eq _ _))) as [B1 B2].
 assert (S=P) by exact (uniq_four F S P [a;b;q;r] U A1 B1 eq_refl NN A2 B2).
 subst P. inversion D;subst. exfalso;auto using in_eq.
Qed.
Definition rich F R x :=
 (8<=? k F R x) && forallb (occupied_at F R) (strip x R).
Definition load F R := mass (filter (rich F R) R).
Definition frequency F x :=
  mass (filter (fun R=>rich F R x) (starF x F)).
Lemma all_occupied F R a b c d : Regular 4 F -> In R F -> Frame R a b c d ->
 coherent F R -> (forall x, In x R -> occupied_at F R x=true) -> k F R a<=7.
Proof.
 intros U I H V A. rewrite (k_count _ _ _ _ _ _ U I H). frame_split H.
 pose proof (shared_limit _ _ _ _ _ _ U I H V A).
 pose proof (shared_limit _ _ _ _ _ _ U I (frame_acbd _ _ _ _ _ H) V A).
 pose proof (shared_limit _ _ _ _ _ _ U I (frame_adbc _ _ _ _ _ H) V A).
 pose proof (ht_cap _ _ b U I ltac:(apply inside;auto)).
 pose proof (ht_cap _ _ c U I ltac:(apply inside;auto)).
 pose proof (ht_cap _ _ d U I ltac:(apply inside;auto)). lia.
Qed.
Lemma row_matching F R : Regular 4 F -> In R F -> coherent F R -> (load F R<=1)%Z.
Proof.
 intros U I V.
 assert (Q:forall x y, In x (filter (rich F R) R) -> In y (filter (rich F R) R) -> x=y).
 { intros x y X Y. destruct (Nat.eq_dec x y);auto.
   apply filter_In in X as [X E]. apply filter_In in Y as [Y G].
   apply andb_true_iff in E as [B E]. apply andb_true_iff in G as [_ G].
   rewrite forallb_forall in E,G. apply Nat.leb_le in B.
   assert (A:forall z, In z R -> occupied_at F R z=true).
   { intros z J. destruct (Nat.eq_dec z x);[apply G|apply E];apply in_strip;split;congruence. }
   destruct (ordered_frame _ _ U I) as (a&b&c&d&m&H&_).
   pose proof (all_occupied _ _ _ _ _ _ U I H V A).
   pose proof (all_occupied _ _ _ _ _ _ U I (frame_bacd _ _ _ _ _ H) V A).
   pose proof (all_occupied _ _ _ _ _ _ U I (frame_cabd _ _ _ _ _ H) V A).
   pose proof (all_occupied _ _ _ _ _ _ U I (frame_dabc _ _ _ _ _ H) V A).
   frame_split H. apply inside in X. destruct X as [<-|[<-|[<-|<-]]];lia. }
 assert (N:NoDup (filter (rich F R) R)) by (apply NoDup_filter,(member_size _ _ U _ I)).
 unfold load,mass. destruct (filter (rich F R) R) as [|x [|y S]];[cbn;lia|cbn;lia|].
 pose proof (Q x y (in_eq _ _) (in_cons _ _ _ (in_eq _ _))). subst y. inversion N;subst. exfalso;auto using in_eq.
Qed.
Local Open Scope Z_scope.
Lemma frequency_total F : Regular 4 F -> tally (frequency F) (points F)=tally (load F) F.
Proof.
 intro U. set (w:=fun x R=>if memb x R then (if rich F R x then 1 else 0) else 0).
 transitivity (tally (fun x=>tally (w x) F) (points F)).
 - apply sum_same. intros x J. unfold frequency. rewrite <- (Z.mul_1_l (mass _)),<-sum_mark.
   unfold starF,w. generalize F at 2 4. intro L. induction L as [|A L IH];[auto|].
   cbn [filter tally]. destruct (memb x A);cbn [tally];lia.
 - rewrite tally_exchange. apply sum_same. intros A I. unfold w.
   rewrite (incidence_tally 4 F A (fun x=>if rich F A x then 1 else 0)) by auto.
   rewrite sum_mark. unfold load. ring.
Qed.
Theorem matching_cut F : Regular 4 F -> (forall R,In R F -> coherent F R) ->
 tally (frequency F) (points F)<=mass F.
Proof.
 intros U V. rewrite (frequency_total _ U).
 replace (mass F) with (mass F*1) by ring. apply sum_below. intros A I;apply row_matching;auto.
Qed.
Theorem cannot_glue F : Regular 4 F -> length F=69%nat ->
 (forall R,In R F -> coherent F R) ->
 tally (frequency F) (points F)=12*3+6*6 -> False.
Proof.
 intros U L V E. pose proof (matching_cut F U V). unfold mass in *. rewrite L in *. lia.
Qed.
Check matching_cut. Print Assumptions matching_cut.
Check cannot_glue. Print Assumptions cannot_glue.
