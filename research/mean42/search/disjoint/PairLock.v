(** Strengthen the support count of SharedPairs.v under an explicit
    no-common-point hypothesis. The argument is otherwise the same. *)
Require Export Relay.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Lemma no_star77 L S : NoDup S -> Regular 4 L -> (forall x,exists r,In r L /\ ~In x r) -> side_two L S ->
 incl S (points L) -> Intersecting (PathProjection.projected L S) -> length S<=4.
Proof.
 intros N U W I V J.
 assert (H:forall r,In r (PathProjection.projected L S) -> length r=2 /\ NoDup r).
 { intros r R;apply cover_rows in R as (a&A&->);split;auto.
   apply inter_NoDup;apply (member_size _ _ U _ A). }
 assert (Y:forall x,exists t,In t (PathProjection.projected L S) /\ ~In x t).
 { intro x;destruct (W x) as (v&P&Q). exists (inter v S).
   split;[apply cover_rows;exists v;auto|intro R;apply in_inter_iff in R;tauto]. }
 destruct (Y 0) as (a&A&_). destruct (H _ A) as [M _].
 destruct a as [|x [|y [|u l]]];try discriminate.
 destruct (Y x) as (b&B&X). destruct (Y y) as (c&C&Z).
 destruct (meet_witness _ _ (J _ _ B C)) as (z&D&E).
 assert (P:forall r t,In r (PathProjection.projected L S) -> In t r -> t=x \/ t=y \/ t=z).
 { intros r t R K. destruct (meet_witness _ _ (J _ _ A R)) as (i&[<-|[<-|[]]]&G).
   - destruct (meet_witness _ _ (J _ _ B R)) as (j&Q&T).
     assert (L1:In y b) by (destruct (meet_witness _ _ (J _ _ A B)) as (p&[<-|[<-|[]]]&O);tauto).
     destruct (pair_either _ _ _ (proj1 (H _ R)) G T ltac:(congruence) t K) as [F|F];[auto|subst t].
     right;apply (pair_either _ _ _ (proj1 (H _ B)) L1 D ltac:(congruence) j Q).
   - destruct (meet_witness _ _ (J _ _ C R)) as (j&Q&T).
     assert (L1:In x c) by (destruct (meet_witness _ _ (J _ _ A C)) as (p&[<-|[<-|[]]]&O);tauto).
     destruct (pair_either _ _ _ (proj1 (H _ R)) G T ltac:(congruence) t K) as [F|F];[auto|subst t].
     destruct (pair_either _ _ _ (proj1 (H _ C)) L1 E ltac:(congruence) j Q);auto. }
 assert (G:incl S [x;y;z]).
 { intros t T;destruct (proj1 (in_points _ _) (V _ T)) as (r&R&K).
   assert (P1:In (inter r S) (PathProjection.projected L S)) by (apply cover_rows;exists r;auto).
   specialize (P _ _ P1 (proj2 (in_inter_iff _ _ _) (conj K T)));simpl;intuition congruence. }
 pose proof (NoDup_incl_length N G);simpl in *;lia.
Qed.

Theorem no_star_cap77 A B S : joined80 A B -> side_two A S -> side_two B S ->
 NoDup S -> (forall t,In t S <-> In t (points A) /\ In t (points B)) ->
 (forall x,exists r,In r (A++B) /\ ~In x r) -> length A+length B<=18.
Proof.
 intros J X Y N V W0.
 pose proof (cross_meets _ _ _ J V) as R.
 assert (T:side_two (A++B) S) by (intros r I;apply in_app_iff in I as [I|I];auto).
 assert (L:length S<=4).
 { destruct (pair_or_stable (PathProjection.projected A S)) as [M|(a&b&I&G&W)].
   2:{ exact (tiny_union _ _ _ N X Y (fun x H=>proj2 (proj1 (V x) H)) R a b I G W). }
   destruct (pair_or_stable (PathProjection.projected B S)) as [M'|(a&b&I&G&W)].
   2:{ exact (tiny_union _ _ _ N Y X (fun x H=>proj1 (proj1 (V x) H))
            (fun y x Y1 X1 L=>R x y X1 Y1 (@Disjoint_sym y x L)) a b I G W). }
   apply (no_star77 _ _ N (proj1 J) W0 T).
   + intros x I. destruct (proj1 (in_points _ _) (proj1 (proj1 (V _) I))) as (v&Z&L).
     apply in_points;exists v;split;auto;apply in_app_iff;auto.
   + unfold PathProjection.projected;rewrite map_app. intros a b I G;apply in_app_iff in I,G.
     destruct I,G;unfold PathProjection.projected in *;auto;intro L;apply (R b a);auto using Disjoint_sym. }
 destruct (pad80 _ N L) as (a&b&c&d&W&I).
 assert (H:NoDup [a;c;b;d] /\ NoDup [a;d;b;c]).
 { repeat match goal with | M:NoDup (_::_) |- _ => inversion M;subst;clear M end.
   simpl in *;split;repeat constructor;simpl;intuition congruence. }
 destruct J as [U K].
 pose proof (complementary_six _ _ _ _ _ _ U K T W).
 pose proof (complementary_six _ _ _ _ _ _ U K T (proj1 H)).
 pose proof (complementary_six _ _ _ _ _ _ U K T (proj2 H)).
 pose proof (bucket_cover _ _ _ _ _ _ U T W I) as Q. rewrite app_length in Q. lia.
Qed.


Definition small_trace77 X P :=
 forall r,In r X -> length (inter r (points P))<=2.

Lemma cut_trace77 X Q P : joined80 X Q -> 11<=length Q ->
 Disjoint (points Q) (points P) -> small_trace77 X P.
Proof.
 intros J L D r R. destruct (member_size _ _ (left80 _ _ J) _ R) as [M N].
 apply (free_upper78 _ _ _ M N D (touch_twice _ _ _ J R L)).
Qed.

Definition locked77 P X :=
 9<=length P /\ joined80 P X /\ small_trace77 X P /\
 exists T,T<>[] /\ joined80 P T /\ small_trace77 T P /\ Disjoint (points X) (points T).

Lemma pair_cover77 P X r x : joined80 P X -> 9<=length P -> small_trace77 X P ->
 universal78 P x -> In r X -> ~In x r ->
 length (inter r (points P))=2 /\ (forall p, In p P -> ~Disjoint (inter r (points P)) p).
Proof.
 intros J L U H R W. split.
 - specialize (U _ R). destruct (le_lt_dec 2 (length (inter r (points P))));[lia|].
   destruct (single78 _ _ _ J R ltac:(lia) l) as (y&Y&T).
   pose proof (unique78 _ _ _ (left80 _ _ J) ltac:(lia) H T);subst y;contradiction.
 - intros p V D. destruct (meet_witness _ _ (proj2 J r p
      (in_or_app _ _ _ (or_intror R)) (in_or_app _ _ _ (or_introl V)))) as (y&Y&T).
   apply (D y);auto;apply in_inter_iff;split;auto;apply in_points;exists p;auto.
Qed.

Lemma transfer77 P X x : locked77 P X -> universal78 P x -> In x (points X) -> universal78 X x.
Proof.
 intros (L&J&H&T&N&K&G&D) U I r R. destruct (in_dec Nat.eq_dec x r) as [Y|Y];auto;exfalso.
 destruct T as [|t T];[contradiction|].
 assert (V:In t (t::T)) by (left;auto).
 assert (Z:~In x t) by (intro Q;apply (D x I),in_points;exists t;auto).
 destruct (pair_cover77 _ _ _ _ J L H U R Y) as [M B].
 destruct (pair_cover77 _ _ _ _ K L G U V Z) as [M' B'].
 apply (covers_intersect78 _ _ _ _ (left80 _ _ J) L U M M'
   ltac:(intro C;apply in_inter_iff in C;tauto)
   ltac:(intro C;apply in_inter_iff in C;tauto) B B').
 intros y A C;apply in_inter_iff in A,C. apply (D y);apply in_points;
   [exists r|exists t];tauto.
Qed.

Definition bond77 P X := exists x, universal78 P x /\ universal78 X x.
Lemma locked_side77 P X S : locked77 P X -> ~bond77 P X ->
 (forall x,In x S <-> In x (points X) /\ In x (points P)) -> side_two X S.
Proof.
 intros K D E r R. pose proof K as (L&J&H&_).
 assert (V:Permutation (inter r S) (inter r (points P))).
 { destruct (member_size _ _ (left80 _ _ (rev80 _ _ J)) _ R) as [_ N].
   apply NoDup_Permutation; auto using inter_NoDup.
   intro t;rewrite !in_inter_iff,E. pose proof (member_Subset_points X r R t);tauto. }
 rewrite (Permutation_length V).
 destruct (le_lt_dec 2 (length (inter r (points P))));[specialize (H _ R);lia|].
 destruct (single78 _ _ _ J R ltac:(lia) l) as (x&I&U).
 exfalso;apply D;exists x;split;auto;apply (transfer77 _ _ _ K U),in_points;exists r;auto.
Qed.

Lemma force_bond77 P X : locked77 P X -> locked77 X P -> 19<=length P+length X ->
 ~ ~bond77 P X.
Proof.
 intros K H L N.
 assert (Y:~bond77 X P) by (intros (x&V&T);apply N;exists x;auto).
 assert (W:forall x,exists r,In r (P++X) /\ ~In x r).
 { intro x. destruct (split_list (P++X) (fun r=>~In x r)) as [G|G].
   - intros r _;destruct (in_dec Nat.eq_dec x r);tauto.
   - exact G.
   - exfalso;apply N;exists x;split;intros r R;destruct (in_dec Nat.eq_dec x r);auto;
       exfalso;apply (G r);[apply in_app_iff;auto|auto|apply in_app_iff;auto|auto]. }
 set (S:=inter (points P) (points X)).
 assert (E:forall x,In x S <-> In x (points P) /\ In x (points X)) by (intro;apply in_inter_iff).
 pose proof (no_star_cap77 _ _ S (proj1 (proj2 K)) (locked_side77 _ _ _ H Y E)
  (locked_side77 _ _ S K N ltac:(intro t;rewrite E;tauto)) ltac:(apply inter_NoDup,points_NoDup) E W).
 lia.
Qed.

Lemma no_big_bond77 P X : joined80 P X -> 21<=length P+length X -> ~bond77 P X.
Proof.
 intros J L (x&I&K). destruct (skips_ge21 _ x (proj1 J) ltac:(rewrite app_length;lia)) as (r&R&Q).
 apply Q;apply in_app_iff in R as [R|R];auto.
Qed.

Lemma no_double_bond77 P X T : Regular 4 P -> 7<=length P -> X<>[] -> T<>[] ->
 Disjoint (points X) (points T) -> bond77 P X -> ~bond77 T P.
Proof.
 intros U L V W D (x&H&I) (y&K&J).
 pose proof (unique78 _ _ _ U L H J);subst y.
 destruct X as [|r X],T as [|t T];try contradiction.
 apply (D x);apply in_points;[exists r;split;[|apply I]|exists t;split;[|apply K]];left;auto.
Qed.
