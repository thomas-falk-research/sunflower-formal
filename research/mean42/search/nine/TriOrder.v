Require Export Second TriDefs.
Import ListNotations.
Local Open Scope nat_scope.

Definition low_at F x := negb (splitb F x) && (Energy.deg F x <? 16)%Z.
Definition mark F x := (splitb F x,low_at F x).
Definition upper F R := filter (fun x=>negb (low_at F x)) R.
Definition ordered F R := sorted_by (splitb F) (upper F R) ++ filter (low_at F) R.
Lemma low_split F x : splitb F x=true -> low_at F x=false.
Proof. unfold low_at;intros E;rewrite E;auto. Qed.
Lemma mark_valid F x : mark F x<>(true,true).
Proof. unfold mark,low_at;destruct (splitb F x);discriminate. Qed.

Lemma order_perm F R : Permutation R (ordered F R).
Proof.
 unfold ordered. eapply Permutation_trans;[apply part_perm with (p:=low_at F)|].
 eapply Permutation_trans;[apply Permutation_app_comm|].
 apply Permutation_app_tail,part_perm.
Qed.

Lemma rank_order F R n x : nth_error (ordered F R) n=Some x ->
 (n <? length (filter (splitb F) (upper F R)))=splitb F x /\
 (n <? length (upper F R))=negb (low_at F x).
Proof.
 unfold ordered. set (H:=upper F R). pose proof (part_perm (splitb F) H) as P.
 fold (sorted_by (splitb F) H) in P. pose proof (Permutation_length P) as L.
 pose proof (filter_length (splitb F) H).
 intro E. destruct (Nat.ltb_spec n (length H)).
 - rewrite nth_error_app1 in E by lia. split;[apply (rank_at _ _ _ _ E)|].
   apply nth_error_In in E. eapply Permutation_in in E;[|apply Permutation_sym;exact P].
   apply filter_In in E. symmetry. tauto.
 - rewrite nth_error_app2 in E by lia. apply nth_error_In,filter_In in E as [_ I].
   assert (J:splitb F x=false) by
    (destruct (splitb F x) eqn:T;auto;rewrite (low_split F x T) in I;discriminate).
   rewrite I,J. split;[apply Nat.ltb_ge;lia|auto].
Qed.

Lemma order_four F R : Regular 4 F -> In R F ->
 exists a b c d m n, m<=n /\ n<=4 /\ Frame R a b c d /\ Permutation R [a;b;c;d] /\
 ordered F R=[a;b;c;d] /\ (0<?m)=splitb F a /\ (1<?m)=splitb F b /\
 (2<?m)=splitb F c /\ (3<?m)=splitb F d /\ negb (0<?n)=low_at F a /\
 negb (1<?n)=low_at F b /\ negb (2<?n)=low_at F c /\ negb (3<?n)=low_at F d.
Proof.
 intros U I. destruct (member_size _ _ U R I) as [L D].
 pose proof (order_perm F R) as P. pose proof (Permutation_length P) as K. rewrite L in K.
 destruct (ordered F R) as [|a [|b [|c [|d [|e T]]]]] eqn:E;try discriminate.
 pose proof (rank_order F R) as Q. rewrite E in Q.
 destruct (Q 0 a eq_refl) as [A A']. destruct (Q 1 b eq_refl) as [B B'].
 destruct (Q 2 c eq_refl) as [C C']. destruct (Q 3 d eq_refl) as [G G'].
 exists a,b,c,d,(length (filter (splitb F) (upper F R))),(length (upper F R)).
 split;[apply filter_length_le|]. split;[unfold upper;rewrite <-L;apply filter_length_le|]. split.
 - split;[exact (Permutation_NoDup P D)|]. split;intros z J;
   [exact (Permutation_in z P J)|exact (Permutation_in z (Permutation_sym P) J)].
 - split;[exact P|]. split;[auto|]. split;auto. split;auto. split;auto. split;auto.
   rewrite A',B',C',G',!negb_involutive. auto.
Qed.

Lemma high_consistent F R x a b c : Regular 4 F -> In R F -> Frame R x a b c ->
 (Energy.deg F x=16%Z \/ (Energy.deg F x=15%Z /\ splitb F a=true /\ splitb F b=true)) ->
 consistent (splitb F a) (splitb F b) (splitb F c)
   (pigment F R x) (pigment F R a) (pigment F R b) (pigment F R c)
   (pair F R x a) (pair F R x b) (pair F R x c)=true.
Proof.
 intros G I H S. pose proof (frame_acbd _ _ _ _ _ H) as J.
 pose proof (frame_adbc _ _ _ _ _ H) as K.
 unfold consistent. rewrite !andb_true_iff. destruct S as [D|[D [A B]]].
 - repeat split.
   + destruct (splitb F a) eqn:T;auto. exact (strong_edge _ _ _ _ _ _ G I H D T).
   + destruct (splitb F b) eqn:T;auto. exact (strong_edge _ _ _ _ _ _ G I J D T).
   + destruct (splitb F c) eqn:T;auto. exact (strong_edge _ _ _ _ _ _ G I K D T).
 - rewrite A,B. repeat split.
   + exact (second_edge _ _ _ _ _ _ G I H D A B).
   + exact (second_edge _ _ _ _ _ _ G I J D B A).
   + destruct (splitb F c) eqn:T;auto. exact (second_edge _ _ _ _ _ _ G I K D T A).
Qed.

Lemma actual_ceiling F R x a b c : Regular 4 F -> in_band F -> In R F ->
 Frame R x a b c -> splitb F x=false ->
 length (starF x F)-8<=ceiling (k F R x) (splitb F a) (splitb F b) (splitb F c)
   (pigment F R x) (pigment F R a) (pigment F R b) (pigment F R c)
   (pair F R x a) (pair F R x b) (pair F R x c).
Proof.
 intros G B I H E. frame_split H.
 assert (X:In x R) by (apply inside;auto).
 pose proof (cost_floor _ _ _ G I X E) as P.
 pose proof (dec_sum (strip x R) (Lx x F)) as L.
 change (s F R x+k F R x=length (Lx x F)) in L. rewrite Lx_eq,map_length in L.
 specialize (B x ltac:(apply in_points;exists R;auto)).
 pose proof (high_consistent _ _ _ _ _ _ G I H) as W.
 unfold ceiling. destruct (consistent _ _ _ _ _ _ _ _ _ _) eqn:T.
 - destruct (five _ _ _ _ _ _) eqn:Z;unfold Energy.deg,mass in B;try lia.
   assert (Energy.deg F x<>16%Z) by (intro S;rewrite (roots16 _ _ _ _ _ _ G I H E S) in Z;discriminate).
   unfold Energy.deg,mass in *;lia.
 - assert (~(8<=s F R x)) by (intro S;rewrite (local_consistent _ _ _ _ _ _ G I H S) in T;discriminate).
   assert (N:Energy.deg F x<>16%Z) by (intro S;specialize (W (or_introl S));congruence).
   destruct (_ && _)%bool eqn:Z.
   + apply andb_true_iff in Z.
     assert (Energy.deg F x<>15%Z) by (intro D;specialize (W (or_intror (conj D Z)));congruence).
     unfold Energy.deg,mass in *;lia.
   + unfold Energy.deg,mass in *;lia.
Qed.
Lemma debit_mono j k : j<=k -> (debit k<=debit j)%Z.
Proof.
 intro L. unfold debit.
 destruct (Nat.leb_spec 8 k),(Nat.leb_spec 7 k),(Nat.leb_spec 6 k),
   (Nat.leb_spec 8 j),(Nat.leb_spec 7 j),(Nat.leb_spec 6 j);lia.
Qed.
Lemma actual_estimate F R x a b c : Regular 4 F -> in_band F -> In R F ->
 Frame R x a b c -> splitb F x=false ->
 (estimate (low_at F x) (k F R x) (splitb F a) (splitb F b) (splitb F c)
   (pigment F R x) (pigment F R a) (pigment F R b) (pigment F R c)
   (pair F R x a) (pair F R x b) (pair F R x c) <= debit (length (starF x F)-8)%nat)%Z.
Proof.
 intros G B I H E. pose proof (actual_ceiling _ _ _ _ _ _ G B I H E) as P.
 frame_split H. assert (X:In x R) by (apply inside;auto).
 unfold estimate,low_at. rewrite E. cbn [negb andb]. destruct (Energy.deg F x <? 16)%Z eqn:W.
 - apply debit_mono. apply Z.ltb_lt in W. unfold Energy.deg,mass in W;lia.
 - apply Z.ltb_ge in W.
   specialize (B x ltac:(apply in_points;exists R;auto)).
   unfold Energy.deg,mass in *. replace (length (starF x F)-8) with 8 in * by lia.
   rewrite (proj2 (Nat.leb_le _ _) P);reflexivity.
Qed.
