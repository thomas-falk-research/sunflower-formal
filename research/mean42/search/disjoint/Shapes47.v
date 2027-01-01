Require Export Link47.
Import ListNotations. Local Open Scope nat_scope.

Definition large_pair47 F R := exists a b c d, Frame R a b c d /\
  (In (root49 F R a b c d) shapes47 \/ (9<=s F R a /\ s F R a<=s F R b /\ s F R b<=10 /\
  need47 (s F R a) (s F R b)<=s F R c+s F R d+pair F R c d)).

Section Fixed.
Variables (F:Family) (R:list nat).
Definition finds_pair47 (q:policy) :=
 forall a b c d, Frame R a b c d ->
 q (s F R a) (s F R b) (s F R c) (s F R d) (ps F R a b c d)=true -> large_pair47 F R.
Lemma find_pair47_left q : finds_pair47 q -> finds_pair47 (left_swap q).
Proof.
 intros T a b c d H. specialize (T _ _ _ _ (frame_bacd _ _ _ _ _ H)).
 unfold ps in T;rewrite (pair_flip F R b a) in T;exact T.
Qed.
Lemma find_pair47_mid q : finds_pair47 q -> finds_pair47 (mid_swap q).
Proof.
 intros T a b c d H. specialize (T _ _ _ _ (frame_acbd _ _ _ _ _ H)).
 unfold ps in T;rewrite (pair_flip F R c b) in T;exact T.
Qed.
Lemma find_pair47_right q : finds_pair47 q -> finds_pair47 (right_swap q).
Proof.
 intros T a b c d H. specialize (T _ _ _ _ (frame_abdc _ _ _ _ _ H)).
 unfold ps in T;rewrite (pair_flip F R d c) in T;exact T.
Qed.
Lemma find_pair47_either q r : finds_pair47 q -> finds_pair47 r -> finds_pair47 (either q r).
Proof.
 intros T S a b c d H;unfold either.
 rewrite orb_true_iff;intros [X|X];[apply (T _ _ _ _ H X)|apply (S _ _ _ _ H X)].
Qed.
Lemma find_pair47_orders q : finds_pair47 q -> finds_pair47 (any_order q).
Proof.
 intro H.
 pose proof (find_pair47_either _ _ H (find_pair47_right _ H)) as T.
 pose proof (find_pair47_either _ _ T (find_pair47_either _ _ (find_pair47_mid _ T) (find_pair47_right _ (find_pair47_mid _ T)))) as U.
 pose proof (find_pair47_left _ U) as A.
 exact (find_pair47_either _ _ U (find_pair47_either _ _ A (find_pair47_either _ _ (find_pair47_mid _ A) (find_pair47_right _ (find_pair47_mid _ A))))).
Qed.

Lemma find_pair47_here : finds_pair47 (either two_big47 match47).
Proof.
 intros a b c d H E. exists a,b,c,d. split;[auto|].
 apply orb_true_iff in E as [E|E].
 - right. unfold two_big47 in E. rewrite !andb_true_iff,!Nat.leb_le in E.
   cbn [ps Profiles.v] in E;tauto.
 - left. unfold match47 in E. destruct (guard47 _ _ _ _ _) eqn:G in E;[|discriminate].
   apply existsb_exists in E as ([L p]&I&X).
   apply andb_true_iff in X as [T Q]. apply eq6_sound49 in Q.
   cbn [fst snd] in T,Q. unfold list_eq_dec49 in T;destruct (list_eq_dec _ _ _);try discriminate.
   subst L p;exact I.
Qed.

Theorem two_sizes47 : Regular 4 F -> In R F -> length (Meeting R F)=47 -> large_pair47 F R.
Proof.
 intros U I G.
 destruct (ordered_frame _ _ U I) as (a&b&c&d&m&H&P&O&L).
 destruct (canon (raw F R a b c d)) as (f&N&K).
 destruct (get_compatible _ _ _ _ _ _ _ _ U I H O L N K) as (J&M&W&A).
 destruct (recover _ _ _ _ _ _ _ U I H N) as (KA&KB&KC&KD&E).
 apply (find_pair47_orders _ find_pair47_here _ _ _ _ H).
 destruct (policy47 (s F R a) (s F R b) (s F R c) (s F R d) (ps F R a b c d)) eqn:Y;auto.
 exfalso. assert (D:length (Meeting R F)<=46).
 { rewrite E. apply (score_sound _ _ _ _ sizes_table47 _ _ _ _ _ _ _ J M W A);[| | | |exact Y].
   all: destruct O as (M1&M2&M3&M4);frame_split H;
     rewrite ?M1,?M2,?M3,?M4,?KA,?KB,?KC,?KD;apply quota_bound;auto;apply inside;auto. }
 lia.
Qed.
End Fixed.

Theorem paired47 F R a b c d : Regular 4 F -> In R F -> 72<=length F ->
 length (Meeting R F)=47 -> Frame R a b c d -> 9<=s F R a -> s F R a<=s F R b -> s F R b<=10 ->
 need47 (s F R a) (s F R b)<=s F R c+s F R d+pair F R c d ->
 False.
Proof.
 intros U I L M H X Y Z O.
 destruct (frame_facts _ _ _ _ _ H) as (AB&_&_&_&_&_&P).
 assert (A:In a R) by (apply P;auto). assert (B:In b R) by (apply P;auto).
 assert (Da:large F R a) by (unfold large;auto).
 assert (Db:large F R b) by (unfold large;split;[exact U|];split;[auto|];split;[auto|lia]).
 destruct (named_large49 _ _ _ Da) as (g&h&G&Xa).
 destruct (named_large49 _ _ _ Db) as (u&v&W&Xb).
 set (i:=10<=?s F R a) in *. set (j:=10<=?s F R b) in *.
 assert (D:i=true -> j=true) by (unfold i,j;rewrite !Nat.leb_le;lia).
 assert (S:matching49 (overlap49 h u)).
 { apply overlap_matching49.
   - intros x y J. apply (f_equal g) in J;rewrite !(proj1 (proj2 G)) in J;exact J.
   - intros x y J. apply (f_equal v) in J;rewrite !(proj1 W) in J;exact J. }
 destruct (ready_all47 i j D _ S) as (p&q&t&k&C&P1&Q1&E&C1&C2&C3).
 pose proof (assembled49 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G W P1 Q1 E C1) as J.

 assert (N:34+overhead49 i j <= length (rest49 F a b)).
 { pose proof (rest_partition49 _ _ _ _ _ H F).
   pose proof (meeting_disjoint_partition R F).
   unfold miss in *. rewrite Xa,Xb in O.
   assert (Q:need47 (nine_ten49 i) (nine_ten49 j)=11+2*overhead49 i j)
    by (destruct i,j;reflexivity).
   rewrite Q in O;lia. }
 exact (reject47 _ _ _ _ _ _ _ _ _ _ _ _ U I ltac:(lia) H X O N J Xa Xb C2 C3).
Qed.

Theorem shape_at47 F R : Regular 4 F -> In R F -> 72<=length F ->
 length (Meeting R F)=47 ->
 exists a b c d, Frame R a b c d /\ In (root49 F R a b c d) shapes47.
Proof.
 intros U I L M. destruct (two_sizes47 _ _ U I M) as (a&b&c&d&H&[V|(X&Y&Z&O)]).
 - exists a,b,c,d;auto.
 - exfalso;exact (paired47 _ _ _ _ _ _ U I L M H X Y Z O).
Qed.

Theorem forced_shapes74 F : Regular 4 F -> length F=74 ->
 exists R a b c d, In R F /\ length (Meeting R F)=47 /\
 Frame R a b c d /\ In (root49 F R a b c d) shapes47.
Proof.
 intros U L. destruct (exact47_at74 _ U L) as (R&I&M).
 destruct (shape_at47 _ _ U I ltac:(lia) M) as (a&b&c&d&H&V).
 exists R,a,b,c,d;auto.
Qed.
