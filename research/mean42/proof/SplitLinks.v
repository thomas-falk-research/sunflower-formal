(** A split link has intersecting meeting neighbourhoods. In a regular link
    this forces complete separation of the two blocks, including all rows. *)
Require Export Ledger.
Import ListNotations. Local Open Scope nat_scope.
Definition intersects_all L :=
 forallb (fun A=>forallb (fun B=>negb (disjointb A B)) L) L.
Definition splitb F x :=
 let L:=Lx x F in forallb (fun Y=>intersects_all (touch Y L)) L.
Lemma all_spec L : intersects_all L=true <-> Intersecting L.
Proof.
 unfold intersects_all,Intersecting. rewrite forallb_forall. split.
 - intros H A B I J. specialize (H _ I). rewrite forallb_forall in H.
   specialize (H _ J). rewrite negb_true_iff,<-Bool.not_true_iff_false,disjointb_correct in H;auto.
 - intros H A I. rewrite forallb_forall. intros B J.
   rewrite negb_true_iff,<-Bool.not_true_iff_false,disjointb_correct. exact (H A B I J).
Qed.
Lemma split_spec F x : splitb F x=true <->
 forall Y, In Y (Lx x F) -> Intersecting (touch Y (Lx x F)).
Proof.
 unfold splitb. rewrite forallb_forall. split;intros G Y J;apply all_spec,G,J.
Qed.
Lemma first_fail {X} (p:X->bool) L : forallb p L=false -> exists x, In x L /\ p x=false.
Proof.
 induction L as [|x L IH];[discriminate|]. cbn [forallb]. destruct (p x) eqn:E.
 - intro H. destruct (IH H) as (y&J&K). exists y;split;auto;right;auto.
 - intro. exists x;split;auto;left;auto.
Qed.
Lemma obstruction F x : splitb F x=false <->
 exists Y B C, In Y (Lx x F) /\ In B (touch Y (Lx x F)) /\
 In C (touch Y (Lx x F)) /\ Disjoint B C.
Proof.
 split.
 - unfold splitb. intro H. apply first_fail in H as (Y&J&H).
   unfold intersects_all in H. apply first_fail in H as (B&K&H).
   apply first_fail in H as (C&G&H). apply negb_false_iff,disjointb_correct in H.
   exists Y,B,C;auto.
 - intros (Y&B&C&J&K&G&H). apply Bool.not_true_iff_false. rewrite split_spec.
   intro T. exact (T _ J _ _ K G H).
Qed.
Lemma split_peak F x : Regular 4 F -> splitb F x=false -> mx F x<=8.
Proof.
 intros U E. apply obstruction in E as (Y&B&C&I&J&K&H).
 set (L:=Lx x F) in *. pose proof (Lx_reg x F U) as P. fold L in P.
 destruct (choose_win L ltac:(intro D;rewrite D in I;contradiction)) as (A&W).
 unfold mx. fold L. rewrite (peak_eq _ _ W).
 destruct (le_dec 9 (num A L)) as [N|N];[|lia]. exfalso.
 destruct (opposite _ _ P (proj1 W) N _ I) as [(_&_&D)|(_&_&D)];rewrite D in J,K.
 - exact (apart_inter 2 _ _ P (proj1 W) _ _ J K H).
 - exact (cross_inter _ _ P (proj1 W) ltac:(lia) _ _ J K H).
Qed.
Lemma separate_blocks L Y : Regular 3 L -> In Y L ->
 (forall A,In A L -> Intersecting (touch A L)) ->
 forall Z, In Z L ->
 (In Z (miss Y L) /\ miss Z L=touch Y L /\ touch Z L=miss Y L) \/
 (In Z (touch Y L) /\ miss Z L=miss Y L /\ touch Z L=touch Y L).
Proof.
 intros U I S Z J.
 assert (Q:forall B A, In B (miss Y L) -> In A (touch Y L) -> Disjoint B A).
 { intros B A D E. apply in_DisjointFrom in D as [D T]. apply in_Meeting in E as [E V].
   destruct (disjointb B A) eqn:G;[apply disjointb_correct,G|].
   exfalso. apply (S A E Y B);[apply in_Meeting|apply in_Meeting|exact T].
   - split;auto. intro H. apply V,Disjoint_sym,H.
   - split;auto. intro H. apply Disjoint_sym,disjointb_correct in H;congruence. }
 pose proof (apart_inter 2 _ _ U I) as A. pose proof (S Y I) as B.
 destruct (disjointb Y Z) eqn:E.
 - left. assert (T:In Z (miss Y L)) by (apply filter_In;auto).
   assert (V:forall X,In X L -> disjointb Z X= negb (disjointb Y X)).
   { intros X P. destruct (disjointb Y X) eqn:F.
     - apply Bool.not_true_iff_false. rewrite disjointb_correct. apply (A Z X T). apply filter_In;auto.
     - apply disjointb_correct,Q;auto. apply filter_In;rewrite F;auto. }
   split;auto. split;apply filter_ext_in;intros X P;rewrite (V X P);[reflexivity|apply negb_involutive].
 - right. assert (T:In Z (touch Y L)) by (apply filter_In;rewrite E;auto).
   assert (V:forall X, In X L -> disjointb Z X=disjointb Y X).
   { intros X P. destruct (disjointb Y X) eqn:F.
     - apply disjointb_correct,Disjoint_sym,Q;auto. apply filter_In;auto.
     - apply Bool.not_true_iff_false. rewrite disjointb_correct. apply (B Z X T). apply filter_In;rewrite F;auto. }
   split;auto. split;apply filter_ext_in;intros X P;rewrite (V X P);auto.
Qed.
Lemma pull_rows (p:row->bool) x F :
 map (strip x) (filter (fun A=>p (strip x A)) (starF x F))=filter p (Lx x F).
Proof.
 rewrite Lx_eq. generalize (starF x F). intro Q. induction Q as [|a Q IH];[reflexivity|].
 cbn [map filter]. destruct (p (strip x a));cbn [map];rewrite IH;auto.
Qed.
Local Open Scope Z_scope.
Definition account F x := tally (fun R=>Ledger.fee F (splitb F) R x) (starF x F).
Theorem account_split F x : Regular 4 F -> In x (points F) -> splitb F x=true ->
 240*(Energy.deg F x-14)<=account F x.
Proof.
 intros U I E. apply in_points in I as (A&I&J).
 pose proof (link_in _ _ _ I J) as K. pose proof (Lx_reg x F U) as T.
 pose proof (proj1 (split_spec _ _) E) as G.
 pose proof (separate_blocks _ _ T K G) as O.
 set (Y:=strip x A) in *. set (p:=fun R=>disjointb Y (strip x R)).
 set (C:=filter p (starF x F)). set (D:=filter (fun R=>negb (p R)) (starF x F)).
 assert (X:map (strip x) C=miss Y (Lx x F)) by (exact (pull_rows (disjointb Y) x F)).
 assert (Z:map (strip x) D=touch Y (Lx x F)) by (exact (pull_rows (fun B=>negb (disjointb Y B)) x F)).
 assert (P:PB 3 (map (strip x) C)) by (rewrite X;apply (apart_PB 2 _ _ T K)).
 assert (Q:PB 3 (map (strip x) D)).
 { rewrite Z. assert (R:Regular 3 (touch Y (Lx x F))) by (apply reg_filter,T).
   destruct R as (W&H&V). split;[auto|]. split;[auto|]. split;[apply G,K|auto]. }
 assert (W:forall R, In R (starF x F) -> In (strip x R) (Lx x F)) by
   (intros;rewrite Lx_eq;apply in_map;auto).
 assert (L:allowance (length C)<=tally (fun R=>Ledger.fee F (splitb F) R x) C).
 { apply (component _ _ _ _ U E);[intros R V;apply filter_In in V;tauto|auto|].
   intros R V. apply filter_In in V as [V B]. rewrite X. unfold view.
   destruct (O _ (W _ V)) as [(_&_&H)|(H&_)];[auto|].
   apply filter_In in H as [_ H]. unfold p in B. rewrite B in H;discriminate. }
 assert (N:allowance (length D)<=tally (fun R=>Ledger.fee F (splitb F) R x) D).
 { apply (component _ _ _ _ U E);[intros R V;apply filter_In in V;tauto|auto|].
   intros R V. apply filter_In in V as [V B]. rewrite Z. unfold view.
   destruct (O _ (W _ V)) as [(H&_)|(_&_&H)];[|auto].
   apply filter_In in H as [_ H]. unfold p in B. rewrite H in B;discriminate. }
 assert (M:Permutation (starF x F) (C++D)) by apply part_perm.
 unfold account,Energy.deg,mass. rewrite (tsum_perm _ _ _ M),tsum_app,(Permutation_length M),app_length.
 unfold allowance in *. lia.
Qed.
Lemma account_exception F x : splitb F x=false -> account F x= -174*Energy.deg F x.
Proof.
 intro E. unfold account,Energy.deg,mass. generalize (starF x F). intro L.
 induction L as [|R L IH];[reflexivity|]. cbn [tally length]. rewrite IH.
 unfold Ledger.fee. rewrite E;lia.
Qed.
Print Assumptions account_split.
Print Assumptions split_peak.
