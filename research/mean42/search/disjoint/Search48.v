Require Export TopPair48.
Import ListNotations. Local Open Scope nat_scope.

Definition large_pair48 F R := exists a b c d, Frame R a b c d /\
  (In (root49 F R a b c d) shapes48 \/ (9<=s F R a /\ s F R a<=s F R b /\ s F R b<=10 /\ 6<=s F R c /\
  need48 (s F R a) (s F R b)<=s F R c+s F R d+pair F R c d)).

Section Fixed.
Variables (F:Family) (R:list nat).
Definition finds_pair48 (q:policy) :=
 forall a b c d, Frame R a b c d ->
 q (s F R a) (s F R b) (s F R c) (s F R d) (ps F R a b c d)=true -> large_pair48 F R.
Lemma find_pair48_left q : finds_pair48 q -> finds_pair48 (left_swap q).
Proof.
 intros T a b c d H. specialize (T _ _ _ _ (frame_bacd _ _ _ _ _ H)).
 unfold ps in T;rewrite (pair_flip F R b a) in T;exact T.
Qed.
Lemma find_pair48_mid q : finds_pair48 q -> finds_pair48 (mid_swap q).
Proof.
 intros T a b c d H. specialize (T _ _ _ _ (frame_acbd _ _ _ _ _ H)).
 unfold ps in T;rewrite (pair_flip F R c b) in T;exact T.
Qed.
Lemma find_pair48_right q : finds_pair48 q -> finds_pair48 (right_swap q).
Proof.
 intros T a b c d H. specialize (T _ _ _ _ (frame_abdc _ _ _ _ _ H)).
 unfold ps in T;rewrite (pair_flip F R d c) in T;exact T.
Qed.
Lemma find_pair48_either q r : finds_pair48 q -> finds_pair48 r -> finds_pair48 (either q r).
Proof.
 intros T S a b c d H;unfold either.
 rewrite orb_true_iff;intros [X|X];[apply (T _ _ _ _ H X)|apply (S _ _ _ _ H X)].
Qed.
Lemma find_pair48_orders q : finds_pair48 q -> finds_pair48 (any_order q).
Proof.
 intro H.
 pose proof (find_pair48_either _ _ H (find_pair48_right _ H)) as T.
 pose proof (find_pair48_either _ _ T (find_pair48_either _ _ (find_pair48_mid _ T) (find_pair48_right _ (find_pair48_mid _ T)))) as U.
 pose proof (find_pair48_left _ U) as A.
 exact (find_pair48_either _ _ U (find_pair48_either _ _ A (find_pair48_either _ _ (find_pair48_mid _ A) (find_pair48_right _ (find_pair48_mid _ A))))).
Qed.

Lemma find_pair48_here : finds_pair48 (either two_big48 match48).
Proof.
 intros a b c d H E. exists a,b,c,d. split;[auto|].
 apply orb_true_iff in E as [E|E].
 - right. unfold two_big48 in E. rewrite !andb_true_iff,!Nat.leb_le in E.
   cbn [ps Profiles.v] in E;tauto.
 - left. unfold match48 in E;apply existsb_exists in E as ([L p]&I&X).
   apply andb_true_iff in X as [T Q]. apply eq6_sound49 in Q.
   cbn [fst snd] in T,Q. unfold list_eq_dec49 in T;destruct (list_eq_dec _ _ _);try discriminate.
   subst L p;exact I.
Qed.

Theorem two_sizes48 : Regular 4 F -> In R F -> length (Meeting R F)=48 -> large_pair48 F R.
Proof.
 intros U I G.
 destruct (ordered_frame _ _ U I) as (a&b&c&d&m&H&P&O&L).
 destruct (canon (raw F R a b c d)) as (f&N&K).
 destruct (get_compatible _ _ _ _ _ _ _ _ U I H O L N K) as (J&M&W&A).
 destruct (recover _ _ _ _ _ _ _ U I H N) as (KA&KB&KC&KD&E).
 apply (find_pair48_orders _ find_pair48_here _ _ _ _ H).
 destruct (policy48 (s F R a) (s F R b) (s F R c) (s F R d) (ps F R a b c d)) eqn:Y;auto.
 exfalso. assert (D:length (Meeting R F)<=47).
 { rewrite E. apply (score_sound _ _ _ _ sizes_table48 _ _ _ _ _ _ _ J M W A);[| | | |exact Y].
   all: destruct O as (M1&M2&M3&M4);frame_split H;
     rewrite ?M1,?M2,?M3,?M4,?KA,?KB,?KC,?KD;apply quota_bound;auto;apply inside;auto. }
 lia.
Qed.
End Fixed.

Lemma valid_all48 : forallb (fun q=>forallb (fun H=>valid49 (plan49 (snd q) H))
 (subs_le 4 root4)) shapes48=true.
Proof. vm_compute;reflexivity. Qed.
Definition try48 S p :=
 forallb (fun H=>if 1+Profiles.pairs p+fold_right Nat.add 0 S+length H=?48
    then walk49 S (plan49 p H) 4 [root4] else true) (subs_le 4 root4).
Lemma root_total48 F R a b c d :
 marked49 F R [a;b;c;d] -> length (Meeting R F)=48 ->
 1+Profiles.pairs (ps F R 0 1 2 3)+fold_right Nat.add 0 [a;b;c;d]+length (missing49 F R)=48.
Proof.
 intros (U&I&E&K) T.
 assert (V:Frame R 0 1 2 3) by (split;[repeat constructor;cbn;lia|exact E]).
 pose proof (proj1 (expand _ _ _ _ _ V F)) as Z.
 rewrite T,(full_ct _ _ U I),!single_length in Z by (apply E;unfold root4;cbn;auto).
 rewrite (missing_count49 _ _ U I E).
 specialize (K 0 ltac:(lia)) as A;specialize (K 1 ltac:(lia)) as B;
 specialize (K 2 ltac:(lia)) as C;specialize (K 3 ltac:(lia)) as D.
 cbn [nth] in A,B,C,D. unfold Profiles.pairs,ps.
 cbn [fold_right i j Profiles.k Profiles.l Profiles.u v];lia.
Qed.

Lemma direct48 : forallb (fun q=>try48 (fst q) (snd q)) shapes48=true.
Proof. vm_compute;reflexivity. Qed.
Lemma choose_step48 S p H :
 In (S,p) shapes48 -> In H (subs_le 4 root4) ->
 1+Profiles.pairs p+fold_right Nat.add 0 S+length H=48 ->
 valid49 (plan49 p H)=true /\ walk49 S (plan49 p H) 4 [root4]=true.
Proof.
 intros V I L.
 assert (from_list:forall (Y:Type) (l:list Y) (f:Y->bool) x,
    forallb f l=true -> In x l -> f x=true).
 { intros Y l f x M;apply forallb_forall;exact M. }
 split.
 - exact (from_list _ _ _ _ (from_list _ _ _ _ valid_all48 V) I).
 - pose proof (from_list _ _ _ _ (from_list _ _ _ _ direct48 V) I) as A.
   change ((if 1+Profiles.pairs p+fold_right Nat.add 0 S+length H=?48
      then walk49 S (plan49 p H) 4 [root4] else true)=true) in A.
   rewrite L in A;exact A.
Qed.

Lemma run_root48 F R a b c d :
 marked49 F R [a;b;c;d] -> length (Meeting R F)=48 ->
 In ([a;b;c;d],ps F R 0 1 2 3) shapes48 -> False.
Proof.
 intros U T V. pose proof (root_total48 _ _ _ _ _ _ U T) as L.
 destruct (choose_step48 _ _ _ V (chosen49 F R) L) as [Q H].
 destruct U as (A&B&C&D).
 assert (J:based49 F 4 [root4]).
 { intros r [<-|[]];split;[exists R;split;auto;apply SetEq_sym,C|].
   split;[exists 0,1;unfold root4;cbn;lia|intros i P;apply (root_mem49 _ _ C),C,P]. }
 apply (walk_sound49 _ F R _ _ _ (conj A (conj B (conj C D))) eq_refl J ltac:(lia) Q);[|exact H].
 intros t m Z;split;[apply (plan_counts49 _ _ A B C),Z|].
 intros x [<-|[]] W. apply (proj1 (proj2 (proj2 (valid_task49 _ _ (tasks49 _ _ Q Z))))).
 eapply SetEq_trans;[|exact W];apply equiv;intro i;rewrite in_inter_iff;tauto.
Qed.
