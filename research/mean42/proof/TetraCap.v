(** If a tetrahedral face has at least six disjoint neighbours, then
    its meeting neighbourhood has size at most eight. *)
Require Export ShadowCap.
Import ListNotations. Local Open Scope nat_scope.
Lemma faces_meet L Q f i j : Regular 3 L -> tetra L Q f ->
 In i Q -> In j Q -> In (f j) (touch (f i) L).
Proof.
 intros U T X Y. destruct (proj2 (proj2 T) j Y) as [B K].
 apply in_Meeting;split;auto. intro D.
 assert (I:incl (f j) [i]).
 { intros z Z. apply K in Z. destruct (Nat.eq_dec z i);[left;auto|].
   exfalso. apply (D z);[apply (proj2 (proj2 (proj2 T) i X))|apply K];tauto. }
 destruct (member_size _ _ U _ B) as [E N]. pose proof (NoDup_incl_length N I);cbn in H;lia.
Qed.
Lemma local_routes L Q f i H : Regular 3 L -> tetra L Q f -> In i Q ->
 Distinct H -> SubFamilySetEq (miss (f i) L) H -> SubFamilySetEq H (miss (f i) L) ->
 (forall J,In J (openTr H) -> length J<=1 -> short_routes H J=true) ->
 length (touch (f i) L)<=8.
Proof.
 intros U T X D C V K.
 destruct (proj2 (proj2 T) i X) as [I F].
 assert (O:forall z,In z (points H) -> ~In z (f i)).
 { intros z Z W. apply in_points in Z as (A&A1&A2).
   destruct (V A A1) as (B&B1&B2). apply in_DisjointFrom in B1 as [_ B1].
   exact (B1 z W (proj1 B2 _ A2)). }
 destruct (positive_row 2 _ _ U I) as [j J]. apply F in J.
 set (P:=project H (f j)).
 assert (PJ:In P (openTr H)).
 { apply (shadow _ _ _ U C V), (faces_meet _ _ _ _ _ U T X (proj1 J)). }
 assert (E:forall z,In z P <-> In z (points H) /\ z=i).
 { intro z. unfold P,project. rewrite in_tr,(proj2 (proj2 (proj2 T) _ (proj1 J))).
   split;intros [A B];split;auto.
   - destruct (Nat.eq_dec z i);auto. exfalso. apply (O _ A),F;tauto.
   - subst;intuition congruence. }
 assert (N:length P<=1).
 { assert (Z:incl P [i]) by (intros z W;apply E in W;left;intuition congruence).
   exact (NoDup_incl_length (tr_NoDup _ _ (points_NoDup H)) Z). }
 specialize (K P PJ N).
 set (W:=map f Q). set (p:=fun A=>if in_dec (list_eq_dec Nat.eq_dec) A W then true else false).
 set (M:=filter (fun A=>negb (p A)) (touch (f i) L)).
 assert (L1:length (filter p (touch (f i) L))<=4).
 { assert (A:incl (filter p (touch (f i) L)) W).
   { intros R G. apply filter_In in G as [_ G]. unfold p in G. destruct (in_dec _ _ _);auto;discriminate. }
   pose proof (NoDup_incl_length (NoDup_filter _ (NoDup_filter _ (SetNoDup_NoDup (proj1 (proj2 U))))) A).
   unfold W in *. rewrite map_length,(proj1 (proj2 T)) in H0;auto. }
 assert (L2:length M<=4).
 { apply (routes_cap _ _ _ _ _ U D V K).
   - apply NoDup_filter,NoDup_filter,SetNoDup_NoDup,U.
   - intros A G;apply filter_In in G;tauto.
   - intros S G. apply filter_In in G as [B G]. unfold p in G.
     destruct (in_dec _ _ _) as [R|R];[discriminate|].
     pose proof (shadow _ _ _ U C V S B) as Sh.
     apply in_Meeting in B as [B A1].
     rewrite <-disjointb_correct,Bool.not_true_iff_false,disjointb_false_iff in A1.
     destruct A1 as (y&Y&Z). apply F in Y.
     assert (A2:forall z,In z S -> In z Q -> z=y).
     { intros z A3 A4. destruct (Nat.eq_dec z y);auto. exfalso.
       exact (R (pair_locks _ _ _ _ _ _ U T B A4 (proj1 Y) A3 Z n)). }
     apply filter_In. split;auto. rewrite andb_true_iff,disjf_correct,forallb_forall. split.
     + intros z A3 A4. apply E in A3. apply in_tr in A4.
       destruct A3 as [_ ->]. specialize (A2 i (proj2 A4) X). intuition congruence.
     + intros A G1. apply negb_true_iff,Bool.not_true_iff_false.
       rewrite andb_true_iff,!disjf_correct. intros [Dp Ds].
       destruct (V A G1) as (R1&G2&G3). apply in_DisjointFrom in G2 as [G2 D1].
       assert (J1:In S (miss R1 L)).
       { apply in_DisjointFrom;split;auto. intros z C1 C2. apply (proj2 G3) in C1.
         apply (Ds z);auto. apply in_tr. split;auto. apply in_points;exists A;auto. }
       destruct (proj2 (proj2 T) y (proj1 Y)) as [M1 M2].
       assert (J2:In (f y) (miss R1 L)).
       { apply in_DisjointFrom;split;auto. intros z C1 C2. apply M2 in C2.
         destruct (Nat.eq_dec z i) as [L3|L3].
         - apply (proj2 G3) in C1. apply (Dp z);auto. apply E;split;auto. apply in_points;exists A;auto.
         - apply (D1 z);[apply F;tauto|auto]. }
       apply (apart_inter 2 _ _ U G2 _ _ J1 J2). intros z M3 M4.
       apply M2 in M4. exact (proj2 M4 (A2 z M3 (proj1 M4))). }
 pose proof (filter_length p (touch (f i) L)). unfold M in L2;lia.
Qed.
Lemma map_tetra L Q f g h : tetra L Q f -> (forall z:nat,g(h z)=z) ->
 tetra (rmapF h L) (rmap h Q) (fun z=>rmap h (f (g z))).
Proof.
 intros (N&D&G) Z. split;[apply (rmap_NoDup _ _ Z),N|]. split;[unfold rmap;rewrite map_length;auto|].
 intros i I. apply in_map_iff in I as (j&<-&J). rewrite Z. specialize (G _ J).
 split;[apply in_map;tauto|]. intro z. split.
 - intro H. apply in_map_iff in H as (y&<-&Y). apply (proj2 G) in Y.
   split;[apply in_map;tauto|]. intro E. apply (f_equal g) in E. rewrite !Z in E;tauto.
 - intros [H W]. apply in_map_iff in H as (y&<-&Y). apply in_map,(proj2 G).
   split;auto;congruence.
Qed.
Theorem tetra_ceiling L Y : Regular 3 L -> tight_face L Y -> 6<=num Y L ->
 length (touch Y L)<=8.
Proof.
 intros U (I&_&_&Q&f&T&J) M.
 destruct (rep_miss _ _ U I) as (K&g&h&X&Z&C&N&D&E).
 pose proof (map_tetra _ _ _ _ _ T Z) as T1.
 destruct U as (U&R&F). destruct (relabel_preserves h g Z 3 3 L U R F) as (U'&R'&_&F').
 apply in_map_iff in J as (i&<-&J).
 assert (S:(fun z=>rmap h (f (g z))) (h i)=rmap h (f i)) by (rewrite Z;auto).
 rewrite <-S in D,E.
 pose proof (local_routes _ _ _ _ _ (conj U' (conj R' F')) T1 (in_map h _ _ J)
   (proj1 (template K C)) D E (fun A=>read_routes K A C ltac:(lia))) as B.
 cbv beta in B. rewrite Z,(proj2 (rel_parts h g Z _ _)),rmapF_length in B. exact B.
Qed.
Print Assumptions tetra_ceiling.
