(** The exceptional trace case for two large singleton systems. *)
Require Export Transversal23 TwoSizes49.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Lemma in_rest49 F a b W : In W (rest49 F a b) <->
 In W F /\ ~In a W /\ ~In b W.
Proof.
 unfold rest49;rewrite filter_In,negb_true_iff,orb_false_iff,!memb_false_iff;tauto.
Qed.
Lemma single_row49 F R c X : In c R -> In X (cell F R [c]) ->
 In X F /\ In c X /\ (forall y, In y R -> In y X -> y=c) /\
 In (strip c X) (singletons F R c).
Proof.
 intros C H. apply filter_In in H as [J M];apply face_spec in M as [A B].
 assert (I:In c X) by (specialize (B c (in_eq _ _));apply in_inter_iff in B;tauto).
 assert (Z:forall y,In y R -> In y X -> y=c).
 { intros y T K. specialize (A y ltac:(apply in_inter_iff;auto));cbn in A;intuition. }
 repeat split;auto. apply in_DisjointFrom;split;[apply link_in;auto|].
 intros y T K;apply in_strip in T,K. apply (proj2 T);apply Z;tauto.
Qed.

Lemma single_away49 F R a b c d S :
 Regular 4 F -> In R F -> Frame R a b c d -> 6<=s F R c ->
 length (Meeting S (rest49 F a b))<=2 ->
 (forall W,In W (rest49 F a b) -> ~Disjoint S W -> length (inter W S)=3) ->
 Disjoint R S -> Disjoint (supp F R c) S.
Proof.
 intros U I H L K Q Z.
 destruct (frame_facts _ _ _ _ _ H) as (AB&AC&AD&BC&BD&CD&P).
 assert (C:In c R) by (apply P;auto).
 assert (sub:incl (cell F R [c]) (rest49 F a b)).
 { intros X J. destruct (single_row49 _ _ _ _ C J) as (V&_&M&_).
   apply in_rest49;split;auto. split;intro E;[apply AC|apply BC];apply M;auto;apply P;auto. }
 assert (some:exists X,In X (cell F R [c]) /\ Disjoint S X).
 { destruct (split_list (cell F R [c]) (Disjoint S)) as [T|T].
   - intros X _;rewrite <-disjointb_correct;destruct (disjointb S X);auto.
   - auto.
   - exfalso. assert (W:incl (cell F R [c]) (Meeting S (rest49 F a b))).
     { intros X J;apply in_Meeting;split;auto. }
     pose proof (NoDup_incl_length (NoDup_filter _ (simple _ U)) W).
     rewrite <-single_length in L by auto;unfold ct,cell in *;lia. }
 destruct some as (X&J&D).
 destruct (single_row49 _ _ _ _ C J) as (V&_&_&M).
 pose proof (apart_PB 2 _ _ (Lx_reg _ _ U) (link_in _ _ _ I C)) as T.
 destruct T as (G&_&E&_). fold (singletons F R c) in G,E.
 intros t Y B. apply in_points in Y as (A&A1&A2).
 destruct (restore F R c A ltac:(exists A;split;auto using SetEq_refl)) as (O&W&J1&J2).
 assert (W1:In W (rest49 F a b)).
 { apply in_rest49;split;auto. split;[rewrite J2|rewrite J2];
   [specialize (O a ltac:(apply P;auto))|specialize (O b ltac:(apply P;auto))];tauto. }
 assert (W2:~Disjoint S W) by (intro G1;apply (G1 t B),J2;auto).
 specialize (Q W W1 W2).
 assert (Y:Subset (inter W S) A).
 { intros x X1;apply in_inter_iff in X1 as (R1&R2). apply J2 in R1.
   destruct R1 as [->|R1];auto;exfalso;apply (Z c C R2). }
 assert (P1:SetEq (inter W S) A).
 { apply Subset_eq_length_SetEq;auto.
   - apply NoDup_filter;exact (proj2 (member_size _ _ U W J1)).
   - unfold Uniform in G;rewrite Forall_forall in G;specialize (G A A1);rewrite Q,(proj1 G);lia. }
 apply (E _ _ A1 M). intros y Y1 Y2. apply (proj2 P1) in Y1.
 apply in_inter_iff in Y1;apply in_strip in Y2;apply (D y);tauto.
Qed.

Theorem rare_trace49 F R a b c d S :
 Regular 4 F -> In R F -> Frame R a b c d -> 6<=s F R c ->
 In a R -> 9<=s F R a -> incl (supp F R a) S ->
 length (Meeting S (rest49 F a b))<=2 ->
 (forall W,In W (rest49 F a b) -> ~Disjoint S W -> length (inter W S)=3) ->
 Disjoint R S -> length (miss R F)<=25.
Proof.
 intros U I H L A T J K Q Z.
 pose proof (single_away49 _ _ _ _ _ _ _ U I H L K Q Z) as Sep.
 destruct (frame_facts _ _ _ _ _ H) as (AB&AC&AD&BC&BD&CD&P).
 assert (C:In c R) by (apply P;auto).
 assert (B:In b R) by (apply P;auto).
 pose proof (apart_PB 2 _ _ (Lx_reg _ _ U) (link_in _ _ _ I C)) as G.
 fold (singletons F R c) in G.
 assert (N:exists t,In t (singletons F R a)).
 { change (9<=length (singletons F R a)) in T.
   destruct (singletons F R a) as [|t l];[simpl in T;lia|exists t;left;auto]. }
 destruct N as (t&N). pose proof (support_in F R a t ltac:(exists t;split;auto using SetEq_refl)) as N1.
 set (V:=miss S (miss R F)).
 assert (M:forall X,In X V -> meets (singletons F R c) X).
 { intros X V1 u U1 O. unfold V,miss in V1.
   apply in_DisjointFrom in V1 as (V1&S1);apply in_DisjointFrom in V1 as (V1&R1).
   assert (M1:incl u (supp F R c)) by (apply support_in;exists u;split;auto using SetEq_refl).
   apply (collision F R a c t u X X [] U A C AC
     ltac:(exists t;split;auto using SetEq_refl) ltac:(exists u;split;auto using SetEq_refl)
     V1 (R1 _ A) (R1 _ C) R1 ltac:(tauto)).
   - rewrite Disjoint_inter_empty;[apply SetEq_refl|].
     intros x X1 X2;apply (Sep x (M1 _ X2)),J,N1,X1.
   - rewrite Disjoint_inter_empty;[apply SetEq_refl|].
     intros x X1 X2;apply (S1 x (J _ (N1 _ X1)) X2).
   - rewrite (Disjoint_inter_empty O);apply SetEq_refl. }
 assert (D:Regular 4 (cell F R [c]++V)).
 { apply (reg_sub _ _ _ U).
   - apply NoDup_app_disjoint.
     + apply NoDup_filter,simple,U.
     + apply NoDup_filter,NoDup_filter,simple,U.
     + intros X X1 X2. unfold V,miss in X2.
       apply in_DisjointFrom in X2 as (X2&_);apply in_DisjointFrom in X2 as (_&X2).
       apply (X2 _ C);exact (proj1 (proj2 (single_row49 _ _ _ _ C X1))).
   - intros X X1;apply in_app_iff in X1 as [X1|X1].
     + apply filter_In in X1;tauto.
     + unfold V,miss in X1;apply in_DisjointFrom in X1 as (X1&_);apply in_DisjointFrom in X1;tauto. }
 assert (E:length (cell F R [c]++V)<=length (singletons F R c)+23).
 { apply transversal23;auto. intros X X1;apply in_app_iff in X1 as [X1|X1];[|apply M,X1].
   destruct (single_row49 _ _ _ _ C X1) as (_&_&_&X2).
   intros r R1 O;apply (proj1 (proj2 (proj2 G)) _ _ R1 X2).
   intros x Y3 Y4;apply (O x Y3);apply in_strip in Y4;tauto. }
 assert (P1:incl (Meeting S (miss R F)) (Meeting S (rest49 F a b))).
 { intros X X1;apply in_Meeting in X1 as (X1&X2);apply in_Meeting;split;auto.
   apply in_DisjointFrom in X1 as (X1&X3);apply in_rest49;split;[auto|split;[exact (X3 a A)|exact (X3 b B)]]. }
 pose proof (NoDup_incl_length (NoDup_filter _ (NoDup_filter _ (simple _ U))) P1) as B1.
 rewrite app_length in E. change (ct F R [c]+length V<=s F R c+23) in E.
 rewrite single_length in E by auto. pose proof (meeting_disjoint_partition S (miss R F)).
 unfold V,miss,Meeting,DisjointFrom in *;lia.
Qed.
