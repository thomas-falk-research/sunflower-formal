(** A triple system with every point saturated has rows in classes of four. *)
Require Export Moment SixEdges.
Import ListNotations. Local Open Scope nat_scope.

Definition full_six (G:Family) :=
 forall x, In x (points G) -> length (starF x G)=6.
Definition wing x A B :=
 negb (disjointb (strip x A) (strip x B)) && memb x B.
Definition near A B := existsb (fun x=>wing x A B) A.
Lemma wing_iff x A B : wing x A B=true <->
 In x B /\ exists y, In y A /\ In y B /\ y<>x.
Proof.
 unfold wing. rewrite andb_true_iff,negb_true_iff,disjointb_false_iff,memb_true_iff.
 split.
 - intros ((y&P&Q)&I). apply in_strip in P,Q. split;[exact I|exists y;tauto].
 - intros (I&y&P&Q&D). split;[exists y;rewrite !in_strip;auto|auto].
Qed.
Lemma near_iff A B : near A B=true <->
 exists x y, In x A /\ In y A /\ In x B /\ In y B /\ x<>y.
Proof.
 unfold near. rewrite existsb_exists. split.
 - intros (x&X&H). apply wing_iff in H as (P&y&Y&Q&D).
   exists x,y;auto.
 - intros (x&y&X&Y&P&Q&D). exists x;split;auto. apply wing_iff;split;auto.
   exists y;auto.
Qed.
Lemma wing_here A B x : In x A -> In x B -> near A B=true -> wing x A B=true.
Proof.
 intros X Y N. apply near_iff in N as (a&b&P&Q&R&S&D).
 apply wing_iff. split;auto. destruct (Nat.eq_dec x a);[exists b|exists a];intuition congruence.
Qed.
Lemma wing_two x y A B : length A=3 -> In x A -> In y A -> x<>y ->
 near A B=wing x A B || wing y A B.
Proof.
 intros L X Y D. apply eq_true_iff_eq;rewrite orb_true_iff. split.
 - intros H. destruct (in_dec Nat.eq_dec x B) as [P|P];[left;apply wing_here;auto|].
   destruct (in_dec Nat.eq_dec y B) as [Q|Q];[right;apply wing_here;auto|].
   exfalso. apply near_iff in H as (a&b&A1&A2&B1&B2&E).
   assert (V:NoDup [x;y;a;b]).
   { repeat constructor;simpl;intuition congruence. }
   assert (K:incl [x;y;a;b] A) by (intros z [<-|[<-|[<-|[<-|[]]]]];auto).
   pose proof (NoDup_incl_length V K);simpl in *;lia.
 - intros [P|P];unfold near;apply existsb_exists;[exists x|exists y];auto.
Qed.
Lemma wing_pair x y A B : In x A -> In y A -> x<>y ->
 wing x A B && wing y A B=memb y B && memb x B.
Proof.
 intros X Y D. apply eq_true_iff_eq;rewrite !andb_true_iff,!wing_iff,!memb_true_iff.
 split;[tauto|]. intros [P Q];split;split;auto;[exists y|exists x];auto.
Qed.
Lemma wing_size x G A : Regular 3 G -> full_six G -> In A G -> In x A ->
 length (filter (wing x A) G)=3.
Proof.
 intros U H I X. pose proof (H x (proj2 (in_points _ _) (ex_intro _ A (conj I X)))) as E.
 assert (V:Regular 2 (Lx x G)) by (exact (reg_link _ _ [x] U ltac:(repeat constructor;auto))).
 assert (K:length (Lx x G)=6) by (rewrite Lx_eq,map_length;assumption).
 rewrite <- (proj2 (saturated_sizes _ _ V K (link_in x _ _ I X))).
 assert (P:forall L,length (filter (wing x A) L)=length (touch (strip x A) (Lx x L))).
 { intro L;rewrite Lx_eq. unfold starF,touch,Meeting,wing.
   induction L as [|B L IH];[auto|]. cbn [filter map].
   destruct (memb x B);cbn [map filter];destruct (negb (disjointb (strip x A) (strip x B)));cbn [length andb];lia. }
 apply P.
Qed.
Lemma wing_common x y A G : Regular 3 G -> full_six G -> In A G ->
 In x A -> In y A -> x<>y ->
 length (filter (fun B=>wing x A B && wing y A B) G)=2.
Proof.
 intros U H I X Y D. assert (X1:In x (points G)) by (apply in_points;exists A;auto).
 assert (V:Regular 2 (Lx x G)) by (exact (reg_link _ _ [x] U ltac:(repeat constructor;auto))).
 assert (K:length (Lx x G)=6) by (rewrite Lx_eq,map_length;apply H;auto).
 assert (Y1:In y (points (Lx x G))).
 { apply in_points. exists (strip x A);split;[apply link_in|apply in_strip];auto. }
 pose proof (saturated_points _ _ V K Y1) as P. rewrite Lx_eq,through_map in P.
 rewrite (proj2 (Nat.eqb_neq _ _) D) in P.
 unfold starF in P. rewrite filter_filter_comm in P. rewrite <- P.
 f_equal. apply filter_ext. intro B. apply wing_pair;auto.
Qed.
Lemma quartet_size G A : Regular 3 G -> full_six G -> In A G ->
 length (filter (near A) G)=4.
Proof.
 intros U H I. destruct (member_size _ _ U _ I) as [L N].
 assert (W:exists x y, In x A /\ In y A /\ x<>y).
 { destruct A as [|x [|y T]];try discriminate. exists x,y;inversion N; simpl in *;intuition congruence. }
 destruct W as (x&y&X&Y&D).
 pose proof (wing_size _ _ _ U H I X) as J. pose proof (wing_size _ _ _ U H I Y) as Q.
 pose proof (wing_common _ _ _ _ U H I X Y D) as R.
 assert (P:forall T,length (filter (near A) T)+length (filter (fun B=>wing x A B && wing y A B) T)=
    length (filter (wing x A) T)+length (filter (wing y A) T)).
 { induction T as [|B T IH];[auto|]. cbn [filter]. rewrite (wing_two _ _ _ _ L X Y D).
   destruct (wing x A B),(wing y A B);cbn [length andb orb];lia. }
 specialize (P G);lia.
Qed.
Lemma same_wing G A B C x : Regular 3 G -> full_six G ->
 In A G -> In B G -> In C G -> In x A -> wing x A B=true -> wing x A C=true ->
 near B C=true.
Proof.
 intros U H I J K X P Q.
 assert (V:Regular 2 (Lx x G)) by (exact (reg_link _ _ [x] U ltac:(repeat constructor;auto))).
 assert (Z:length (Lx x G)=6) by (rewrite Lx_eq,map_length;apply H,in_points;exists A;auto).
 destruct (saturated_components _ _ V Z (link_in x _ _ I X)) as (_&_&_&T&_).
 unfold wing in P,Q. rewrite andb_true_iff,memb_true_iff in P,Q.
 destruct P as [P Y],Q as [Q W].
 assert (M:~Disjoint (strip x B) (strip x C)).
 { apply T;unfold touch,Meeting;apply filter_In;split;auto;apply link_in;auto. }
 rewrite <-disjointb_correct in M. apply Bool.not_true_iff_false,disjointb_false_iff in M as (y&S&R).
 apply in_strip in S,R. apply near_iff. exists x,y;intuition congruence.
Qed.
Lemma quartet_closure G A B C : Regular 3 G -> full_six G ->
 In A G -> In B G -> In C G -> near A B=true -> near A C=true -> near B C=true.
Proof.
 intros U H I J K P Q. pose proof P as R. apply near_iff in R as (x&y&X&Y&M&N&D).
 rewrite (wing_two _ _ _ _ (proj1 (member_size _ _ U _ I)) X Y D) in Q.
 apply orb_true_iff in Q as [Q|Q].
 - eapply (same_wing G A B C x);auto. apply wing_here;auto.
 - eapply (same_wing G A B C y);auto. apply wing_here;auto.
Qed.
Lemma near_sym A B : near A B=true -> near B A=true.
Proof. rewrite !near_iff. intros (x&y&P);exists x,y;tauto. Qed.
Lemma quartets G : Regular 3 G -> full_six G -> Nat.divide 4 (length G).
Proof.
 intros U H.
 assert (R:forall n L, length L=n -> NoDup L -> incl L G ->
    (forall A B, In A L -> In B G -> near A B=true -> In B L) -> Nat.divide 4 n).
 { induction n using lt_wf_ind. intros L E N J K.
   destruct L as [|A L];[subst;exists 0;auto|]. set (B:=A::L) in *.
   assert (I:In A B) by (left;auto). assert (I1:In A G) by auto.
   assert (P:Permutation (filter (near A) B) (filter (near A) G)).
   { apply NoDup_Permutation;[apply NoDup_filter,N|apply NoDup_filter,SetNoDup_NoDup,U|].
     intro z. rewrite !filter_In. split;intros [V W];split;auto. eapply K;eauto. }
   pose proof (Permutation_length P) as D. rewrite (quartet_size _ _ U H I1) in D.
   set (C:=filter (fun z=>negb (near A z)) B).
   pose proof (filter_length (near A) B) as F. fold C in F.
   assert (V:Nat.divide 4 (length C)).
   { apply (H0 (length C) ltac:(lia) C eq_refl (NoDup_filter _ N)).
     - eapply incl_tran;[apply incl_filter|exact J].
     - intros z w Z W T. unfold C in *. apply filter_In in Z as [Z X].
       apply filter_In;split;[eapply K;eauto|]. rewrite negb_true_iff in X |- *.
       apply Bool.not_true_iff_false. intro Y.
       enough (near A z=true) by congruence.
       apply (quartet_closure G w);auto;apply near_sym;auto. }
   destruct V as [p V]. exists (1+p). lia. }
 apply (R _ G eq_refl);auto using SetNoDup_NoDup,incl_refl. apply SetNoDup_NoDup,U.
Qed.
Lemma constant_if_tight {A} (f:A->Z) T b :
 (forall z, In z T -> (f z<=b)%Z) -> tally f T=(mass T*b)%Z ->
 forall z, In z T -> f z=b.
Proof.
 induction T as [|y T IH];intros M E z J;[contradiction|].
 assert (K:forall z, In z T -> (f z<=b)%Z) by (intros;apply M;right;auto).
 pose proof (sum_below _ _ _ K). specialize (M y (in_eq _ _)).
 cbn [tally] in E. unfold mass in *. cbn [length] in E. rewrite Nat2Z.inj_succ in E.
 destruct J as [<-|J];[nia|apply IH;auto;nia].
Qed.
Theorem no_short18 F x : Regular 4 F -> (mx F x<=6)%nat -> deg F x<>18%Z.
Proof.
 intros U H D. destruct (short_window _ _ U H) as (_&_&P&_). specialize (P D).
 pose proof (short_link _ _ U H) as M. pose proof (Lx_reg x F U) as V.
 assert (A:mass (Lx x F) = 18%Z) by (unfold mass;rewrite Lx_eq,map_length;exact D).
 set (G:=Lx x F) in *. pose proof (incidence_budget _ _ V) as Q.
 assert (E:tally (deg G) (points G)=(mass (points G)*6)%Z) by (rewrite P,Q,A;reflexivity).
 pose proof (constant_if_tight _ _ _ (fun y J=>proj2 (M y J)) E) as Y.
 assert (T:full_six G).
 { intros y I. specialize (Y y I). unfold deg,mass in Y. lia. }
 destruct (quartets G V T) as (p&B). unfold mass in A;lia.
Qed.

Local Open Scope Z_scope.
Theorem intersecting_cap17 F : Regular 4 F -> Intersecting F ->
 (21<=length F)%nat -> capped F 17.
Proof.
 intros U J L x I. destruct (star_dichotomy _ _ U J L I) as [D|[H D]].
 - unfold deg,mass;lia.
 - pose proof (no_short18 _ _ U H). unfold deg,mass in *;lia.
Qed.
Theorem focus17 F : Regular 4 F -> Intersecting F -> (30<=length F)%nat ->
 exists x,In x (points F) /\ maximal F x /\ 11<=deg F x<=17 /\
 splitb F x=false /\ (mx F x<=8)%nat /\
 (35<=mass F -> 13<=deg F x) /\
 (deg F x=17 -> (mx F x<=6)%nat /\
   9<=mass (points (Lx x F))<=10 /\
   exists y, In y (points (Lx x F)) /\ deg (Lx x F) y=6).
Proof.
 intros U J L. destruct (focus30 _ U J L) as (x&I&M&D&S&P&Q&R).
 exists x. pose proof (intersecting_cap17 _ U J ltac:(lia) x I).
 split;auto. split;auto. split;[unfold deg,mass in *;lia|].
 split;auto. split;auto. split;[unfold deg,mass;lia|].
 intro E. specialize (Q ltac:(unfold deg,mass in E;lia)).
 destruct (short_window _ _ U Q) as (_&T&_&W). split;auto. split;auto. apply W;lia.
Qed.
