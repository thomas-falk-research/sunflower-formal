(** At every order from 69 onward the maximum meeting count is at most 46. *)
Require Export DemandAt69 MaxPairs69.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Theorem big_pair_at69 F R a b c d : Regular 4 F -> In R F -> 69<=length F ->
 length (Meeting R F)=47 -> Frame R a b c d -> 9<=s F R a -> s F R a<=s F R b -> s F R b<=10 ->
 need47 (s F R a) (s F R b)<=s F R c+s F R d+pair F R c d ->
 32<=s F R a+s F R b+(s F R c+s F R d+pair F R c d) -> False.
Proof.
 intros U I L M H X Y Z O O2.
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
   unfold miss in *. rewrite Xa,Xb in O,O2.
   assert (Q:need47 (nine_ten49 i) (nine_ten49 j)=11+2*overhead49 i j)
    by (destruct i,j;reflexivity).
   rewrite Q in O;destruct i,j;cbn [overhead49 nine_ten49] in *;lia. }
 exact (reject47 _ _ _ _ _ _ _ _ _ _ _ _ U I ltac:(lia) H X O N J Xa Xb C2 C3).
Qed.

Section Fixed.
Variables (F:Family) (R:list nat).
Definition avoids69 (q:policy) :=
 forall a b c d, Frame R a b c d ->
 q (s F R a) (s F R b) (s F R c) (s F R d) (ps F R a b c d)=true -> False.
Lemma avoid69_left q : avoids69 q -> avoids69 (left_swap q).
Proof.
 intros T a b c d H. specialize (T _ _ _ _ (frame_bacd _ _ _ _ _ H)).
 unfold ps in T;rewrite (pair_flip F R b a) in T;exact T.
Qed.
Lemma avoid69_mid q : avoids69 q -> avoids69 (mid_swap q).
Proof.
 intros T a b c d H. specialize (T _ _ _ _ (frame_acbd _ _ _ _ _ H)).
 unfold ps in T;rewrite (pair_flip F R c b) in T;exact T.
Qed.
Lemma avoid69_right q : avoids69 q -> avoids69 (right_swap q).
Proof.
 intros T a b c d H. specialize (T _ _ _ _ (frame_abdc _ _ _ _ _ H)).
 unfold ps in T;rewrite (pair_flip F R d c) in T;exact T.
Qed.
Lemma avoid69_either q r : avoids69 q -> avoids69 r -> avoids69 (either q r).
Proof.
 intros T S a b c d H;unfold either.
 rewrite orb_true_iff;intros [X|X];[apply (T _ _ _ _ H X)|apply (S _ _ _ _ H X)].
Qed.
Lemma avoid69_orders q : avoids69 q -> avoids69 (any_order q).
Proof.
 intro H.
 pose proof (avoid69_either _ _ H (avoid69_right _ H)) as T.
 pose proof (avoid69_either _ _ T (avoid69_either _ _ (avoid69_mid _ T) (avoid69_right _ (avoid69_mid _ T)))) as U.
 pose proof (avoid69_left _ U) as A.
 exact (avoid69_either _ _ U (avoid69_either _ _ A (avoid69_either _ _ (avoid69_mid _ A) (avoid69_right _ (avoid69_mid _ A))))).
Qed.

Hypotheses (U:Regular 4 F) (I:In R F) (L:69<=length F) (M:length (Meeting R F)=47).

Lemma avoid69_big : avoids69 big69.
Proof.
 intros a b c d H E. unfold big69 in E. rewrite !andb_true_iff,!Nat.leb_le in E.
 cbn [ps Profiles.v] in E. apply (big_pair_at69 _ _ _ _ _ _ U I L M H);tauto.
Qed.

Lemma avoid69_demands : avoids69 (fun a b c d p=>demands47 a b c d (Profiles.i p)).
Proof.
 intros a b c d H E. unfold demands47 in E. cbn [ps Profiles.i] in E.
 rewrite !andb_true_iff,!orb_true_iff,!andb_true_iff,!Nat.eqb_eq,!Nat.leb_le in E.
 assert (K:Frame R c d a b).
 { apply (frame_order _ _ _ _ _ _ _ _ _ H).
   exact (Permutation_app_comm [a;b] [c;d]). }
 apply (two_groups_at69 _ _ _ _ _ _ U L I M K);tauto.
Qed.

Lemma avoid69_six : avoids69 (fun a b c d p=>
 if (a<=?b)&&(b<=?c)&&(c<=?d) then small_six47 ([a;b;c;d],p) else false).
Proof.
 intros a b c d H P. destruct ((_<=?_)&&(_<=?_)&&(_<=?_)) eqn:Y0;try discriminate.
 change (small_six47 (root49 F R a b c d)=true) in P.
 unfold small_six47 in P;apply existsb_exists in P as ([T p]&J&E).
   apply andb_true_iff in E as [A B];cbn [fst snd] in A,B.
   apply eq6_sound49 in B. unfold list_eq_dec49 in A.
   destruct (list_eq_dec _ _ _) as [D|D];try discriminate.
   unfold root49 in D,B;cbn [fst snd] in D,B. subst T p.
   destruct (move_root49 _ _ _ _ _ _ U I H) as (F1&Y&Q&R1&R2).
   rewrite R1 in J. exfalso;exact (run_root47 _ _ _ _ _ _ Q (eq_trans R2 M) J).
Qed.

Theorem exclude47_at69 : False.
Proof.
 destruct (ordered_frame _ _ U I) as (a&b&c&d&m&H&P&O&L0).
 destruct (canon (raw F R a b c d)) as (f&N&K).
 destruct (get_compatible _ _ _ _ _ _ _ _ U I H O L0 N K) as (J&M0&W&A).
 destruct (recover _ _ _ _ _ _ _ U I H N) as (KA&KB&KC&KD&E).
 apply (avoid69_orders _ (avoid69_either _ _ avoid69_big (avoid69_either _ _ avoid69_demands avoid69_six)) _ _ _ _ H).
 destruct (route69 (s F R a) (s F R b) (s F R c) (s F R d) (ps F R a b c d)) eqn:Y;auto.
 assert (D:length (Meeting R F)<=46).
 { rewrite E. apply (score_sound _ _ _ _ route_checked69 _ _ _ _ _ _ _ J M0 W A);[| | | |exact Y].
   all: destruct O as (M1&M2&M3&M4);frame_split H;
     rewrite ?M1,?M2,?M3,?M4,?KA,?KB,?KC,?KD;apply quota_bound;auto;apply inside;auto. }
 lia.
Qed.
End Fixed.

Theorem cap46_at69 F : Regular 4 F -> 69<=length F ->
 forall R,In R F -> length (Meeting R F)<=46.
Proof.
 intros U L R I. pose proof (cap47_at69 _ U L R I).
 destruct (le_dec (length (Meeting R F)) 46);auto.
 exfalso;apply (exclude47_at69 _ _ U I L);lia.
Qed.

Theorem remaining_window69 F : Regular 4 F -> 69<=length F<=71 ->
 exists R,In R F /\ 44<=length (Meeting R F)<=46 /\ length F<=length (Meeting R F)+26.
Proof.
 intros U N. destruct (score_window69 _ U ltac:(lia)) as (R&I&D&H&_).
 pose proof (cap46_at69 _ U ltac:(lia) R I). exists R;split;auto;lia.
Qed.

Theorem g4_68_of_three_scores :
 (forall F R,Regular 4 F -> length F=69 -> In R F -> 44<=length (Meeting R F)<=46 -> False) ->
 GAtMost 4 68.
Proof.
 intro H. apply g4_68_of_window69. intros F R U N I T.
 pose proof (cap46_at69 _ U ltac:(lia) R I). apply (H F R U N I);lia.
Qed.
