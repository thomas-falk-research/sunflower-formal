Require Export Plans.
Require Export Selected.
Import ListNotations.
Definition fee n := if n =? 7 then 2 else 0.
Lemma classify k : In k catalogue -> 7<=length k ->
 (exists A, Key (fam k) A (fee (length k))) /\
 (9<=length k -> forall A, In A (fam k) -> Key (fam k) A 0).
Proof.
 intros I H. pose proof (certified k I) as E. unfold accepts in E.
 destruct (Nat.eq_dec (length k) 7) as [U|U].
 { rewrite U in *. split;[eexists; apply plan_key; exact E|lia]. }
 destruct (Nat.eq_dec (length k) 8) as [V|V].
 { rewrite V in *. split;[eexists; apply plan_key; exact E|lia]. }
 assert (9<=length k) as B by lia.
 assert (E1:forallb (fun a=>price (fam k) a 0) (fam k)=true).
 { remember (length k) as n in E,B. clear Heqn. destruct n as [|[|[|[|[|[|[|[|[|n]]]]]]]]];try lia;exact E. }
 rewrite forallb_forall in E1. unfold fee. apply Nat.eqb_neq in U;rewrite U.
 split.
 - destruct (fam k) as [|A L] eqn:G.
   + unfold fam in G. apply (f_equal (@length _)) in G. rewrite map_length in G. simpl in G. lia.
   + exists A;split;[left;auto|apply E1;left;auto].
 - intros _ A J;split;auto.
Qed.
Lemma refund L Y : Regular 3 L -> In Y L -> 7<=num Y L ->
 exists B, In B (miss Y L) /\ length (touch B (touch Y L)) <= fee (num Y L).
Proof.
 intros U I G. destruct (rep_miss _ _ U I) as (k&g&h&X&Z&C&N&D&E).
 destruct (proj1 (classify _ C ltac:(lia))) as [A T].
 destruct U as (U&R&F). destruct (relabel_preserves h g Z 3 3 L U R F) as (U'&R'&_&F').
 destruct (usable _ _ _ _ _ (conj U' (conj R' F')) D E T) as [B [J P]].
 rewrite (proj1 (rel_parts h g Z Y L)) in J. apply in_map_iff in J as (B0&<-&J).
 rewrite (proj2 (rel_parts h g Z Y L)), (proj2 (rel_parts h g Z B0 (touch Y L))),rmapF_length,N in P.
 exists B0;auto.
Qed.
Lemma separated L Y : Regular 3 L -> In Y L -> 9<=num Y L ->
 forall B A, In B (miss Y L) -> In A (touch Y L) -> Disjoint B A.
Proof.
 intros U I G B S J K. destruct (rep_miss _ _ U I) as (k&g&h&X&Z&C&N&D&E).
 destruct U as (U&R&F). destruct (relabel_preserves h g Z 3 3 L U R F) as (U'&R'&_&F').
 assert (T:In (rmap h B) (miss (rmap h Y) (rmapF h L))).
 { rewrite (proj1 (rel_parts h g Z Y L)). apply in_map,J. }
 assert (M:In (rmap h S) (touch (rmap h Y) (rmapF h L))).
 { rewrite (proj2 (rel_parts h g Z Y L)). apply in_map,K. }
 destruct (D _ T) as [A [J1 W]].
 destruct ((proj2 (classify _ C ltac:(lia))) ltac:(lia) _ J1) as [_ L0].
 apply andb_true_iff in L0 as [L0 _]. apply Nat.leb_le in L0.
 apply (proj1 (rel_dis h g Z B S)).
 destruct (disjointb (rmap h B) (rmap h S)) eqn:Q;[apply disjointb_correct;auto|].
 exfalso. assert (I1:In (project (fam k) (rmap h S)) (paid (fam k) A)).
 { apply filter_In. split;[exact (shadow _ _ _ (conj U' (conj R' F')) D E _ M)|].
   apply negb_true_iff,Bool.not_true_iff_false. rewrite disjf_correct.
   apply (proj1 (projection_hit _ _ _ (rmap h S) J1 (SetEq_sym W))).
   rewrite <- disjointb_correct,Q;discriminate. }
 destruct (paid (fam k) A);[contradiction|simpl in L0;lia].
Qed.
Lemma dec_sum Y L : num Y L + length (touch Y L) = length L.
Proof. apply meeting_disjoint_partition. Qed.
Lemma at_most L Y : Regular 3 L -> In Y L -> num Y L<=10.
Proof. intros H I. destruct (apart_PB 2 _ _ H I) as (U&D&V&N). exact (triple_max _ U D V N). Qed.
Lemma cap16 L Y : Regular 3 L -> win L Y -> 7<=num Y L<=8 -> length L<=16.
Proof.
 intros H [I G] Q. destruct (refund _ _ H I ltac:(lia)) as [B [J M]].
 apply in_DisjointFrom in J as [J _]. specialize (G _ J).
 pose proof (dec_sum B (touch Y L)). pose proof (dec_sum Y L).
 assert (num B (touch Y L)<=num B L).
 { unfold num,miss,DisjointFrom,touch,Meeting. rewrite filter_filter_comm.
   apply length_filter_impl. intros x _ E. apply andb_true_iff in E;tauto. }
 unfold fee in M. destruct (Nat.eqb_spec (num Y L) 7);lia.
Qed.
Lemma cross_inter L Y : Regular 3 L -> In Y L -> 8<=num Y L ->
 Intersecting (touch Y L).
Proof.
 intros H I G. destruct (refund _ _ H I ltac:(lia)) as [B [J M]].
 unfold fee in M. destruct (Nat.eqb_spec (num Y L) 7);[lia|].
 assert (D:forall C, In C (touch Y L) -> Disjoint B C).
 { intros C K. destruct (disjointb B C) eqn:Q;[apply disjointb_correct;auto|].
   assert (In C (touch B (touch Y L))) by (apply filter_In;split;[exact K|rewrite Q;reflexivity]).
   destruct (touch B (touch Y L));[contradiction|simpl in M;lia]. }
 intros A A' K K'. apply (apart_inter 2 L B H (proj1 (proj1 (in_DisjointFrom _ _ _) J)) A A');
 apply in_DisjointFrom;split;[apply in_Meeting in K;tauto|auto|apply in_Meeting in K';tauto|auto].
Qed.
Lemma opposite L Y : Regular 3 L -> In Y L -> 9<=num Y L ->
 forall Z, In Z L ->
 (In Z (miss Y L) /\ miss Z L=touch Y L /\ touch Z L=miss Y L) \/
 (In Z (touch Y L) /\ miss Z L=miss Y L /\ touch Z L=touch Y L).
Proof.
 intros U I N Z J. pose proof (separated _ _ U I N) as Q.
 pose proof (apart_inter 2 _ _ U I) as A. pose proof (cross_inter _ _ U I ltac:(lia)) as B.
 destruct (disjointb Y Z) eqn:E.
 - left. assert (T:In Z (miss Y L)) by (apply filter_In;auto).
   assert (V:forall X,In X L -> disjointb Z X= negb (disjointb Y X)).
   { intros X P. destruct (disjointb Y X) eqn:F.
     - apply Bool.not_true_iff_false. rewrite disjointb_correct. apply (A Z X T). apply filter_In;auto.
     - apply disjointb_correct,Q;auto. apply filter_In;rewrite F;auto. }
   split;auto. split;apply filter_ext_in;intros X P;rewrite (V X P);[reflexivity|apply negb_involutive].
 - right. assert (T:In Z (touch Y L)) by (apply filter_In;rewrite E;auto).
   assert (V:forall X, In X L -> disjointb Z X=disjointb Y X).
   { intros X P. destruct (disjointb Y X) eqn:F.
     - apply disjointb_correct,Disjoint_sym,Q;auto. apply filter_In;auto.
     - apply Bool.not_true_iff_false. rewrite disjointb_correct. apply (B Z X T). apply filter_In;rewrite F;auto. }
   split;auto. split;apply filter_ext_in;intros X P;rewrite (V X P);auto.
Qed.
Print Assumptions cap16.
Print Assumptions opposite.
