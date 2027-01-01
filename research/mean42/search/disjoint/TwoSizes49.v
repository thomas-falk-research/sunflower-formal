Require Export TopPair49.
Import ListNotations. Local Open Scope nat_scope.

Definition large_pair49 F R := exists a b c d, Frame R a b c d /\
  9<=s F R a /\ s F R a<=s F R b /\ s F R b<=10 /\ 6<=s F R c /\
  pair_need49 (s F R a) (s F R b)<=s F R c+s F R d+pair F R c d.

Section Fixed.
Variables (F:Family) (R:list nat).
Definition finds_pair49 (q:policy) :=
 forall a b c d, Frame R a b c d ->
 q (s F R a) (s F R b) (s F R c) (s F R d) (ps F R a b c d)=true -> large_pair49 F R.
Lemma find_pair49_left q : finds_pair49 q -> finds_pair49 (left_swap q).
Proof.
 intros T a b c d H. specialize (T _ _ _ _ (frame_bacd _ _ _ _ _ H)).
 unfold ps in T;rewrite (pair_flip F R b a) in T;exact T.
Qed.
Lemma find_pair49_mid q : finds_pair49 q -> finds_pair49 (mid_swap q).
Proof.
 intros T a b c d H. specialize (T _ _ _ _ (frame_acbd _ _ _ _ _ H)).
 unfold ps in T;rewrite (pair_flip F R c b) in T;exact T.
Qed.
Lemma find_pair49_right q : finds_pair49 q -> finds_pair49 (right_swap q).
Proof.
 intros T a b c d H. specialize (T _ _ _ _ (frame_abdc _ _ _ _ _ H)).
 unfold ps in T;rewrite (pair_flip F R d c) in T;exact T.
Qed.
Lemma find_pair49_either q r : finds_pair49 q -> finds_pair49 r -> finds_pair49 (either q r).
Proof.
 intros T S a b c d H;unfold either.
 rewrite orb_true_iff;intros [X|X];[apply (T _ _ _ _ H X)|apply (S _ _ _ _ H X)].
Qed.
Lemma find_pair49_orders q : finds_pair49 q -> finds_pair49 (any_order q).
Proof.
 intro H.
 pose proof (find_pair49_either _ _ H (find_pair49_right _ H)) as T.
 pose proof (find_pair49_either _ _ T (find_pair49_either _ _ (find_pair49_mid _ T) (find_pair49_right _ (find_pair49_mid _ T)))) as U.
 pose proof (find_pair49_left _ U) as A.
 exact (find_pair49_either _ _ U (find_pair49_either _ _ A (find_pair49_either _ _ (find_pair49_mid _ A) (find_pair49_right _ (find_pair49_mid _ A))))).
Qed.

Lemma find_pair49_here : finds_pair49 two_big49.
Proof.
 intros a b c d H E. exists a,b,c,d. unfold two_big49 in E.
 rewrite !andb_true_iff,!Nat.leb_le in E. cbn [ps Profiles.v] in E. tauto.
Qed.

Theorem two_sizes49 : Regular 4 F -> In R F -> length (Meeting R F)>=49 -> large_pair49 F R.
Proof.
 intros U I G.
 destruct (ordered_frame _ _ U I) as (a&b&c&d&m&H&P&O&L).
 destruct (canon (raw F R a b c d)) as (f&N&K).
 destruct (get_compatible _ _ _ _ _ _ _ _ U I H O L N K) as (J&M&W&A).
 destruct (recover _ _ _ _ _ _ _ U I H N) as (KA&KB&KC&KD&E).
 apply (find_pair49_orders _ find_pair49_here _ _ _ _ H).
 destruct (any_order two_big49 (s F R a) (s F R b) (s F R c) (s F R d) (ps F R a b c d)) eqn:Y;auto.
 exfalso. assert (D:length (Meeting R F)<=48).
 { rewrite E. apply (score_sound _ _ _ _ sizes_table49 _ _ _ _ _ _ _ J M W A);[| | | |exact Y].
   all: destruct O as (M1&M2&M3&M4);frame_split H;
     rewrite ?M1,?M2,?M3,?M4,?KA,?KB,?KC,?KD;apply quota_bound;auto;apply inside;auto. }
 lia.
Qed.
End Fixed.

Definition rest49 F a b := filter (fun W=>negb (memb a W||memb b W)) F.
Lemma rest_partition49 R a b c d : Frame R a b c d ->
 forall F, length (rest49 F a b) =
    length (miss R F)+s F R c+s F R d+pair F R c d.
Proof.
 intro H. destruct (frame_facts _ _ _ _ _ H) as (AB&AC&AD&BC&BD&CD&P).
 assert (W:In c R) by (apply P;auto). assert (X:In d R) by (apply P;auto).
 intro F. rewrite <- (single_length _ _ _ W),<- (single_length _ _ _ X).
 unfold pair. induction F as [|A F IH];[reflexivity|].
 assert (S:length (rest49 (A::F) a b) =
     Book.bit (negb (memb a A||memb b A))+length (rest49 F a b)).
 { unfold rest49;cbn [filter];destruct (negb (memb a A||memb b A));reflexivity. }
 assert (T:length (miss R (A::F))=
     Book.bit (negb (negb (disjointb R A)))+length (miss R F)).
 { unfold miss,DisjointFrom;cbn [filter];destruct (disjointb R A);reflexivity. }
 rewrite S,T,IH,(hit4 _ _ _ _ _ A H),!cnt_cons.
 rewrite !(face4 _ _ _ _ _ _ A H) by
  (intros z I;simpl in I;intuition subst;auto).
 assert (D:forall i j L, memb i (j::L) = (Nat.eqb i j || memb i L)).
 { intros i j L. apply boolProp;rewrite memb_true_iff,orb_true_iff,Nat.eqb_eq,memb_true_iff. simpl;intuition congruence. }
 rewrite !D.
 assert (N:forall i,memb i []=false) by (intro;apply memb_false_iff;simpl;auto). rewrite !N.
 repeat match goal with
 | |- context [Nat.eqb ?x ?x] => rewrite (Nat.eqb_refl x)
 | |- context [Nat.eqb ?x ?y] => let E:=fresh in assert (E:Nat.eqb x y=false) by (apply Nat.eqb_neq;congruence);rewrite E;clear E
 end.
 destruct (memb a A),(memb b A),(memb c A),(memb d A);
 cbv [Bool.eqb negb andb orb bit]; lia.
Qed.

Theorem rest_load49 F R : Regular 4 F -> In R F -> length (Meeting R F)=49 ->
 75<=length F ->
 exists a b c d, Frame R a b c d /\
  9<=s F R a /\ s F R a<=s F R b /\ s F R b<=10 /\ 6<=s F R c /\
  pair_need49 (s F R a) (s F R b)<=s F R c+s F R d+pair F R c d /\
  26<=length (miss R F) /\ 40<=length (rest49 F a b).
Proof.
 intros U I E L. destruct (two_sizes49 F R U I ltac:(lia)) as (a&b&c&d&H&A&B&C&D&K).
 pose proof (meeting_disjoint_partition R F).
 pose proof (rest_partition49 _ _ _ _ _ H F).
 assert (T:14<=pair_need49 (s F R a) (s F R b)).
 { unfold pair_need49;repeat destruct (_=?_);lia. }
 exists a,b,c,d;split;[exact H|];unfold miss in *;repeat split;lia.
Qed.
