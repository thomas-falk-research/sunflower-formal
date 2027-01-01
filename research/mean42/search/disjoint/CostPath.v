(** One orientation must block every inexpensive middle subfamily. *)
Require Export TwoWay CostTable.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.

Definition offer78 A B := exists X,part80 X B /\ 11<=mass X /\
 forall r,In r A -> (length (inter r (points X))<=2)%nat.

Lemma exact_side78 A X S : joined80 A X -> 11<=mass X ->
 (forall r,In r A -> (length (inter r (points X))<=2)%nat) ->
 (forall t,In t S <-> In t (points A) /\ In t (points X)) -> side_two A S.
Proof.
 intros J M H E r R. specialize (H _ R).
 pose proof (touch_twice _ _ _ J R ltac:(unfold mass,row in *;lia)).
 assert (V:Permutation (inter r S) (inter r (points X))).
 { destruct (member_size _ _ (left80 _ _ J) _ R) as [_ N].
   apply NoDup_Permutation;auto using inter_NoDup. intro t;rewrite !in_inter_iff,E.
   pose proof (member_Subset_points A r R t);tauto. }
 rewrite (Permutation_length V);lia.
Qed.

Lemma clash78 A B : joined80 A B -> offer78 A B -> offer78 B A -> False.
Proof.
 intros J (X&I&L&H) (Y&K&M&G). pose proof (keep80 _ _ _ _ J K I) as W.
 set (S:=inter (points Y) (points X)).
 assert (E:forall t,In t S <-> In t (points Y) /\ In t (points X)) by (intro;apply in_inter_iff).
 pose proof (exact_side78 _ _ _ W L (fun r R=>H _ (proj2 K _ R)) E) as V.
 pose proof (exact_side78 _ _ S (rev80 _ _ W) M (fun r R=>G _ (proj2 I _ R))
     ltac:(intro t;rewrite E;tauto)) as T.
 pose proof (shared_support_cap _ _ _ W V T ltac:(apply inter_NoDup,points_NoDup) E).
 unfold mass,row in *;lia.
Qed.

Lemma blocked78 P A B X : joined80 P A -> joined80 A B -> ~offer78 A B ->
 part80 X B -> 11<=mass X -> mass P-10<=lack X P.
Proof.
 intros H J O I M. destruct (Z_le_dec (mass P-10) (lack X P));auto;exfalso.
 set (U:=isolated P X).
 assert (L:11<=mass U) by (pose proof (clean_count P X) as V;rewrite lack_flip in V;unfold U;lia).
 assert (V:part80 U P) by (apply subfilter79,(left80 _ _ H)).
 assert (D:Disjoint (points U) (points X)) by (intros t E;apply left_over78 in E;tauto).
 pose proof (self79 _ (left80 _ _ J)) as T.
 pose proof (split_ge11 _ _ _ (inter (points A) (points X))
   (keep80 _ _ _ _ H V T) (keep80 _ _ _ _ J T I)
   ltac:(unfold mass,row in *;lia) ltac:(unfold mass,row in *;lia)
   D (fun t=>in_inter_iff _ _ _)) as Y.
 apply O;exists X;repeat split;try apply I;auto. intros r R.
 assert (K:incl (inter r (points X)) (inter r (inter (points A) (points X)))).
 { intros t Q;apply in_inter_iff in Q;rewrite !in_inter_iff.
   pose proof (member_Subset_points A r R t);tauto. }
 rewrite <- (Y _ R). apply NoDup_incl_length;auto;apply inter_NoDup,(member_size _ _ (left80 _ _ J) _ R).
Qed.

Lemma peel78 k P B : NoDup B -> 11<=mass B -> mass (cheap_k k P B)<=10 ->
 exists X,part80 X B /\ mass X=11 /\ lack X P+(mass B-11)*(k+1)<=lack B P.
Proof.
 intros N L H. assert (E:exists n:nat,mass B=11+Z.of_nat n).
 { exists (Z.to_nat (mass B-11));lia. }
 destruct E as (n&E). revert B N L H E. induction n as [|n IH];intros B N L H E.
 - exists B;split;[split;auto;apply incl_refl|split;nia].
 - destruct (split_list B (fun b=>k<mass (Meeting b P))) as [R|R].
   + intros b _;destruct (Z_lt_dec k (mass (Meeting b P)));tauto.
   + destruct R as (b&I&G). apply in_split in I as (U&V&->).
     assert (W:Permutation (U++b::V) (b::U++V)) by (apply Permutation_sym,Permutation_middle).
     pose proof (Permutation_NoDup W N) as N1. apply NoDup_cons_iff in N1 as [_ N1].
     assert (J:incl (U++V) (U++b::V)) by (intros r T;rewrite in_app_iff in *;cbn [In];tauto).
     assert (C:mass (cheap_k k P (U++V))<=mass (cheap_k k P (U++b::V))).
     { apply Nat2Z.inj_le,NoDup_incl_length;[apply NoDup_filter,N1|].
       intros r T;apply filter_In in T as [T Y];apply filter_In;auto. }
     assert (S:mass (U++b::V)=mass (U++V)+1).
     { unfold mass;rewrite !app_length;cbn [length];lia. }
     destruct (IH _ N1 ltac:(lia) ltac:(lia) ltac:(lia)) as (X&[A F]&D&K).
     exists X;split;[split;auto;apply (incl_tran F J)|].
     unfold lack in *;rewrite (tsum_perm _ _ _ W);cbn [tally];split;nia.
   + assert (I:incl B (cheap_k k P B)).
     { intros b V;apply filter_In;split;auto;apply Z.leb_le;specialize (R b V);lia. }
     pose proof (NoDup_incl_length N I);unfold mass,row in *;lia.
Qed.

Lemma depth_ready78 p l : 11<=p ->
 0<=depth78 p l /\ (11+3*depth78 p l<=p \/
 (11+2*depth78 p l<=p /\ 4*depth78 p l<p /\ l<=3)).
Proof.
 unfold depth78. intro L. destruct (Z.leb_spec l 3);
 repeat match goal with |- context [Z.leb ?a ?b] => destruct (Z.leb_spec a b) end;lia.
Qed.

Lemma price_paid78 P A B l h : joined80 P A -> joined80 A B ->
 11<=mass P -> 11<=mass B -> limited78 l B P -> limited78 h P B ->
 ~offer78 A B -> price78 (mass P) (mass B) l h<=lack P B.
Proof.
 intros H J L M I K O.
 set (k:=depth78 (mass P) l).
 assert (R:0<=k /\ (11+3*k<=mass P \/ (11+2*k<=mass P /\ 4*k<mass P /\ l<=3)))
   by (apply depth_ready78;auto).
 pose proof (left80 _ _ (rev80 _ _ J)) as U.
 assert (V:part80 (cheap_k k P B) B) by (apply subfilter79,U).
 assert (C:mass (cheap_k k P B)<=10).
 { destruct (Z_le_dec (mass (cheap_k k P B)) 10);auto;exfalso.
   apply O;exists (cheap_k k P B);split;auto;split;[lia|].
   intros r T. destruct R as [R [R1|(R1&R2&R3)]].
   - apply (sparse_upper_k _ _ _ _ _ R H R1 T).
   - eapply (two_way_upper k l P A _ r (rev80 _ _ H)
       (keep80 _ _ _ _ J (self79 _ (left80 _ _ J)) V) T);try lia.
     + intros b G;apply filter_In in G as [_ G];apply Z.leb_le,G.
     + exact (limited_sub78 _ _ _ _ I V). }
 unfold price78;fold k. destruct (Z.leb_spec h k) as [G|G].
 - assert (T:incl B (cheap_k k P B)).
   { intros b T;apply filter_In;split;auto;apply Z.leb_le;specialize (K b T);lia. }
   pose proof (NoDup_incl_length (simple _ U) T);unfold mass,row in *;lia.
 - rewrite Bool.orb_false_l.
   destruct ((11+2*h<=?mass P) && (4*h<?mass P) && (3*l<?mass B))%bool eqn:D.
   + rewrite !andb_true_iff,!Z.ltb_lt,Z.leb_le in D.
     exfalso;apply O;exists B;split;[apply self79,U|split;auto].
     intros r T;exact (two_way_upper _ _ _ _ _ _ (rev80 _ _ H) J T K I
       ltac:(lia) ltac:(lia) ltac:(lia)).
   + destruct (peel78 _ _ _ (simple _ U) M C) as (X&T&S&Q).
     pose proof (blocked78 _ _ _ _ H J O T ltac:(lia)). rewrite lack_flip;lia.
Qed.

Definition meets_price78 a b c d e x y :=
 exists i,In i (ways78 a b c d e) /\ fst i<=x /\ snd i<=y.

Theorem path_choices78 A B C D (E:Family) :
 joined80 A B -> joined80 B C -> joined80 C D ->
 limited78 (mass C+mass D-28) C A -> limited78 (mass E+mass A-28) A C ->
 limited78 (mass A+mass B-28) B D -> limited78 (mass D+mass E-28) D B ->
 meets_price78 (mass A) (mass B) (mass C) (mass D) (mass E) (lack A C) (lack B D).
Proof.
 intros H J K I L V T. unfold meets_price78,ways78.
 pose proof (lack_pos A C);pose proof (lack_pos B D).
 destruct ((11<=?mass A) && (11<=?mass B) && (11<=?mass C) && (11<=?mass D))%bool eqn:R.
 2:{ exists (0,0);cbn;auto. }
 rewrite !andb_true_iff,!Z.leb_le in R.
 destruct (Z_le_dec (price78 (mass A) (mass C) (mass C+mass D-28) (mass E+mass A-28))
   (lack A C)) as [X|X].
 - eexists;split;[left;reflexivity|cbn [fst snd];auto].
 - eexists;split;[right;left;reflexivity|cbn [fst snd];split;auto].
   rewrite lack_flip. apply (price_paid78 _ _ _ _ _ (rev80 _ _ K) (rev80 _ _ J)
     ltac:(lia) ltac:(lia) V T). intro O. apply X.
   apply (price_paid78 _ _ _ _ _ H J ltac:(lia) ltac:(lia) I L).
   intro W;exact (clash78 _ _ J W O).
Qed.

Lemma to_table78 a b c d e r s t u v :
 a+b+c+d+e=78 ->
 28<=c+d<=34 -> 28<=d+e<=34 -> 28<=e+a<=34 -> 28<=a+b<=34 -> 28<=b+c<=34 ->
 meets_price78 a b c d e r s -> meets_price78 b c d e a s t ->
 meets_price78 c d e a b t u -> meets_price78 d e a b c u v -> meets_price78 e a b c d v r ->
 r+u<=a*(c+d-28) -> s+v<=b*(d+e-28) -> t+r<=c*(e+a-28) ->
 u+s<=d*(a+b-28) -> v+t<=e*(b+c-28) ->
 2340+2*(r+s+t+u+v)<=a*(c+d)+b*(d+e)+c*(e+a)+d*(a+b)+e*(b+c) ->
 cases78 a b c d e=true.
Proof.
 intros W A B C D E (i&I&R1&S2) (j&J&S1&T2) (k&K&T1&U2) (m&M&U1&V2) (n&N&V1&R2) H1 H2 H3 H4 H5 F.
 apply (five78 _ _ _ _ _ W A B C D E). unfold viable78.
 apply existsb_exists;exists i;split;auto. apply existsb_exists;exists j;split;auto.
 apply existsb_exists;exists k;split;auto. apply existsb_exists;exists m;split;auto.
 apply existsb_exists;exists n;split;auto.
 assert (R:Z.max (fst i) (snd n)<=r) by (apply Z.max_lub;auto).
 assert (S:Z.max (fst j) (snd i)<=s) by (apply Z.max_lub;auto).
 assert (T:Z.max (fst k) (snd j)<=t) by (apply Z.max_lub;auto).
 assert (U:Z.max (fst m) (snd k)<=u) by (apply Z.max_lub;auto).
 assert (V:Z.max (fst n) (snd m)<=v) by (apply Z.max_lub;auto).
 unfold possible78;rewrite !andb_true_iff,!Z.leb_le;lia.
Qed.
