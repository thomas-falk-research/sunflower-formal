(** Tetrahedra in a sunflower-free triple family.  The four labelled
    faces are actual rows, regardless of the order of their elements. *)
Require Export ColourBound.
Import ListNotations. Local Open Scope nat_scope.
Definition tetra (L:Family) Q (f:nat->row) :=
 NoDup Q /\ length Q=4 /\ forall i, In i Q ->
 In (f i) L /\ forall z, In z (f i) <-> In z Q /\ z<>i.

Lemma face_choice L Q : NoDup Q -> length Q=4 ->
 (forall i,In i Q -> exists R, In R L /\ forall z,In z R <-> In z Q /\ z<>i) ->
 exists f,tetra L Q f.
Proof.
 intros N D H.
 assert (G:forall X:list nat,incl X Q -> exists f:nat->row,forall i,In i X ->
    In (f i) L /\ forall z,In z (f i) <-> In z Q /\ z<>i).
 { induction X as [|x X IH];intro J;[exists (fun _=>[]);contradiction|].
   destruct (IH (fun i I=>J _ (or_intror I))) as [f T].
   destruct (H x (J x (in_eq _ _))) as [B P].
   exists (fun i=>if Nat.eqb i x then B else f i).
   intros i I. destruct (Nat.eqb_spec i x);[subst;auto|]. apply T. destruct I;congruence. }
 destruct (G Q (incl_refl Q)) as [f T]. exists f;split;auto.
Qed.
Lemma distinct_faces L Q f : tetra L Q f ->
 forall X, NoDup X -> incl X Q -> NoDup (map f X).
Proof.
 intros (_&_&H) X N. induction N as [|x X D N IH];intros J;[constructor|].
 cbn [map]. constructor.
 - intro E. apply in_map_iff in E as [y [E I]].
   pose proof (J y (or_intror I)) as Y. pose proof (J x (in_eq _ _)) as A.
   assert (In x (f y)) by (apply (proj2 (H y Y));split;[auto|congruence]).
   rewrite E,(proj2 (H x A)) in H0. tauto.
 - apply IH. intros y I;apply J;right;auto.
Qed.
Lemma pair_locks L Q f A x y :
 Regular 3 L -> tetra L Q f -> In A L ->
 In x Q -> In y Q -> In x A -> In y A -> x<>y -> In A (map f Q).
Proof.
 intros U T I X Y B C D. destruct U as (U&V&M).
 destruct (strip_info _ _ (proj1 T) X) as [N E].
 destruct (strip_info _ _ N (proj2 (in_strip x y Q) (conj Y (not_eq_sym D)))) as [N1 E1].
 set (K:=strip y (strip x Q)).
 assert (J:incl K Q) by (intros z G;unfold K in G;rewrite !in_strip in G;tauto).
 assert (P:incl (map f K) (filter (containsb [x;y]) L)).
 { intros A1 H. apply in_map_iff in H as (z&<-&H).
   destruct (proj2 (proj2 T) z (J _ H)) as [A1 W]. apply filter_In. split;auto.
   apply containsb_true_iff. unfold K in H. rewrite !in_strip in H.
   intros a [<-|[<-|[]]];apply W;intuition congruence. }
 assert (R:NoDup [x;y]) by (repeat constructor;simpl;intuition).
 pose proof (@top_link_degree_three_uniform L [x;y] U V R eq_refl M) as Cap.
 change (length (filter (containsb [x;y]) L)<=2) in Cap.
 assert (G:length (filter (containsb [x;y]) L)<=length (map f K)).
 { rewrite map_length. unfold K. rewrite E1,E,(proj1 (proj2 T)). exact Cap. }
 assert (O:In A (filter (containsb [x;y]) L)).
 { apply filter_In. split;auto. apply containsb_true_iff. intros a [<-|[<-|[]]];auto. }
 pose proof (NoDup_length_incl (distinct_faces _ _ _ T _ N1 J) G P A O) as Z.
 apply in_map_iff in Z as (z&<-&H). apply in_map,J,H.
Qed.
Lemma meets_all_faces L Q f A : Regular 3 L -> tetra L Q f -> In A L ->
 (forall i,In i Q -> ~ Disjoint (f i) A) -> In A (map f Q).
Proof.
 intros U T I G.
 assert (J:forall i,In i Q -> exists y, In y Q /\ In y A /\ y<>i).
 { intros i B. specialize (G _ B).
   rewrite <-disjointb_correct,Bool.not_true_iff_false,disjointb_false_iff in G.
   destruct G as (y&H&M). rewrite (proj2 (proj2 (proj2 T) i B)) in H. exists y;tauto. }
 assert (P:exists i,In i Q).
 { pose proof (proj1 (proj2 T)). destruct Q;[discriminate|eauto using in_eq]. }
 destruct P as [i E]. destruct (J i E) as (x&X&B&_). destruct (J x X) as (y&Y&C&D).
 exact (pair_locks _ _ _ _ _ _ U T I X Y B C ltac:(congruence)).
Qed.

(** A face with five occurrences at each of its vertices cannot touch a
    different tetrahedron there. Three rows from each side must overlap. *)
Definition bounded_face L A := In A L /\
 (forall x,In x A -> length (starF x L)<=5) /\
 exists Q f,tetra L Q f /\ In A (map f Q).
Definition tight_face L A := In A L /\ 5<=num A L /\
 (forall x,In x A -> length (starF x L)<=5) /\
 exists Q f,tetra L Q f /\ In A (map f Q).
Lemma three_at L Q f x : tetra L Q f -> In x Q ->
 exists W, NoDup W /\ length W=3 /\ incl W (starF x L) /\ incl W (map f Q).
Proof.
 intros T X. destruct (strip_info _ _ (proj1 T) X) as [N E].
 assert (J:incl (strip x Q) Q) by (intros z H;apply in_strip in H;tauto).
 exists (map f (strip x Q)). split;[apply (distinct_faces _ _ _ T);auto|].
 split;[rewrite map_length,E,(proj1 (proj2 T));reflexivity|]. split.
 - intros A H. apply in_map_iff in H as (i&<-&B).
   destruct (proj2 (proj2 T) i (J _ B)) as [I W]. apply filter_In. split;auto.
   apply memb_true_iff,W. apply in_strip in B;intuition congruence.
 - intros A H. apply in_map_iff in H as (i&<-&B). apply in_map,J,B.
Qed.
Lemma joined_bounded L A Q f x : Regular 3 L -> bounded_face L A -> tetra L Q f ->
 In x A -> In x Q -> In A (map f Q).
Proof.
 intros U (I&D&P&g&T&E) V X Y.
 apply in_map_iff in E as (a&<-&G).
 pose proof (proj2 (proj2 (proj2 T) _ G)) as M.
 destruct (three_at _ _ _ _ T (proj1 (proj1 (M x) X))) as (W&N&K&B&H).
 destruct (three_at _ _ _ _ V Y) as (W'&N'&K'&B'&H').
 assert (J:exists A,In A W /\ In A W').
 { set (test:=fun A=>if in_dec (list_eq_dec Nat.eq_dec) A W' then true else false).
   destruct (existsb test W) eqn:O.
   - apply existsb_exists in O as (A&L1&O). exists A. unfold test in O.
     destruct (in_dec _ _ _);auto;discriminate.
   - exfalso. assert (R:NoDup (W++W')).
     { apply NoDup_app_disjoint;auto. intros A P1 P2. apply Bool.not_true_iff_false in O.
       apply O,existsb_exists. exists A. split;auto. unfold test. destruct (in_dec _ _ _);tauto. }
     assert (M1:incl (W++W') (starF x L)) by (apply incl_app;assumption).
     pose proof (NoDup_incl_length R M1) as C. rewrite app_length in C.
     specialize (D _ X);lia. }
 destruct J as (R&J&J'). apply H,in_map_iff in J as (b&<-&G1).
 apply H',in_map_iff in J' as (c&E&G2).
 assert (Z:incl (g b) Q).
 { intros z L0. rewrite <-E in L0. apply (proj2 (proj2 (proj2 V) _ G2)) in L0;tauto. }
 destruct (member_size _ _ U _ (proj1 (proj2 (proj2 T) _ G1))) as [L1 N1].
 assert (F:exists X:row, NoDup X /\ length X>=2 /\ incl X (g b) /\ incl X (g a)).
 { destruct (in_dec_nat a (g b)) as [L2|L2].
   - exists (strip a (g b)). destruct (strip_info _ _ N1 L2) as [N2 L3].
     split;auto. split;[lia|]. split;intros z O;apply in_strip in O;[tauto|].
     apply M. destruct O as [O R]. apply (proj2 (proj2 (proj2 T) _ G1)) in O;tauto.
   - exists (g b). split;auto. split;[lia|]. split;[apply incl_refl|]. intros z O. apply M.
     pose proof (proj1 (proj2 (proj2 (proj2 T) _ G1) z) O). split;[tauto|congruence]. }
 destruct F as ([|y [|z R]]&N2&L2&O&P1);try (cbn in L2;lia).
 inversion N2 as [|? ? Ny ?]. apply (pair_locks _ _ _ _ y z U V I);[apply Z,O|apply Z,O|apply P1|apply P1|];simpl;try tauto. intro D1;apply Ny;simpl;auto.
Qed.

Lemma joined_face L A Q f x : Regular 3 L -> tight_face L A -> tetra L Q f ->
 In x A -> In x Q -> In A (map f Q).
Proof. intros U (I&_&B). apply joined_bounded;auto. split;auto. Qed.

Lemma tight_in_one L A B Q f : Regular 3 L -> tight_face L A ->
 In B L -> tetra L Q f -> In B (map f Q) -> In A (map f Q).
Proof.
 intros U T I V J.
 destruct (existsb (fun x=>memb x Q) A) eqn:G.
 - apply existsb_exists in G as (x&X&Y). apply memb_true_iff in Y.
   exact (joined_face _ _ _ _ _ U T V X Y).
 - exfalso.
   assert (E:forall i,In i Q -> In (f i) (miss A L)).
   { intros i O. destruct (proj2 (proj2 V) i O) as [K R].
     apply in_DisjointFrom;split;auto. intros x X Y. apply R in Y.
     apply Bool.not_true_iff_false in G. apply G,existsb_exists.
     exists x;split;auto;apply memb_true_iff;tauto. }
   assert (D:incl (miss A L) (map f Q)).
   { intros S P. apply (meets_all_faces _ _ _ _ U V).
     - apply in_DisjointFrom in P;tauto.
     - intros i K. exact (apart_inter 2 L A U (proj1 T) _ _ (E i K) P). }
   pose proof (NoDup_incl_length (NoDup_filter _ (SetNoDup_NoDup (proj1 (proj2 U)))) D) as N.
   rewrite map_length,(proj1 (proj2 V)) in N. exact (Nat.lt_irrefl 4 (Nat.le_trans _ _ _ (proj1 (proj2 T)) N)).
Qed.
Theorem four_tight_faces L S : Regular 3 L -> NoDup S ->
 (forall A,In A S -> tight_face L A) -> length S<=4.
Proof.
 intros U N G. destruct S as [|B S];[cbn;lia|].
 destruct (G B (in_eq _ _)) as (I&_&_&Q&f&V&J).
 assert (K:incl (B::S) (map f Q)).
 { intros A X. exact (tight_in_one _ _ _ _ _ U (G _ X) I V J). }
 pose proof (NoDup_incl_length N K). rewrite map_length,(proj1 (proj2 V)) in H. exact H.
Qed.
Print Assumptions four_tight_faces.
