(** Relabelling a complete exception preserves its multiset of positive
    pair multiplicities. The first field counts distinct neighbours. *)
Require Export StarCost Neighbours16.
Import ListNotations. Local Open Scope nat_scope.

Definition counts15 H :=
 let q:=map (Energy.deg H) (points H) in
 length q :: map (fun d=>length (filter (Z.eqb (Z.of_nat d)) q)) [1;2;3;4;5;6].
Definition lists15 :=
 [[13;2;1;2;5;3;0]; [12;1;0;3;5;3;0]; [12;0;2;2;5;3;0];
  [12;1;1;0;8;2;0]; [10;0;0;2;4;1;3]; [10;0;0;0;6;3;1]].
Definition listed15 H := if in_dec (list_eq_dec Nat.eq_dec) (counts15 H) lists15 then true else false.
Lemma check_counts : forallb (fun K=>listed15 (fam K)) leaves15=true.
Proof. exact (eq_refl true <: forallb (fun K=>listed15 (fam K)) leaves15=true). Qed.

Lemma same_counts15 L K g h : (forall i:nat,g(h i)=i) ->
 Permutation (map rowmask (rmapF h L)) K ->
 SubFamilySetEq (rmapF h L) (fam K) -> SubFamilySetEq (fam K) (rmapF h L) ->
 counts15 L=counts15 (fam K).
Proof.
 intros J S A B.
 assert (P:Permutation (map h (points L)) (points (fam K))).
 { apply NoDup_Permutation;[apply (rmap_NoDup h g J),points_NoDup|apply points_NoDup|].
   intro y. rewrite in_map_iff,in_points. split.
   - intros (z&<-&Z). apply in_points in Z as (T&U&V).
     destruct (A (rmap h T) (in_map _ _ _ U)) as (R&R1&R2).
     exists R;split;auto. apply R2,in_map;auto.
   - intros (R&I&Y). destruct (B R I) as (T&U&V).
     apply in_map_iff in U as (D&<-&U). apply (proj1 V) in Y.
     apply in_map_iff in Y as (z&<-&Z). exists z;split;auto. apply in_points;exists D;auto. }
 assert (E:forall x,Energy.deg L x=Energy.deg (fam K) (h x)).
 { intro x. pose proof (Permutation_map bits S) as Q.
   change (Permutation (fam (map rowmask (rmapF h L))) (fam K)) in Q.
   transitivity (Energy.deg (rmapF h L) (h x)).
   - unfold Energy.deg,mass. rewrite (rel_star22 _ _ J),rmapF_length;auto.
   - rewrite <-normal_deg. unfold Energy.deg,mass,starF.
     pose proof (tsum_perm (fun A=>if memb (h x) A then 1%Z else 0%Z) _ _ Q) as T.
     rewrite !sum_mark in T. unfold mass in T;lia. }
 assert (T:Permutation (map (Energy.deg L) (points L)) (map (Energy.deg (fam K)) (points (fam K)))).
 { eapply Permutation_trans;[|apply Permutation_map,P]. rewrite map_map.
   replace (map (Energy.deg L) (points L)) with (map (fun x=>Energy.deg (fam K) (h x)) (points L));
    [reflexivity|apply map_ext;intro x;symmetry;apply E]. }
 unfold counts15. rewrite (Permutation_length T). f_equal. apply map_ext. intro d.
 pose proof (tsum_perm (fun i=>if Z.eqb (Z.of_nat d) i then 1%Z else 0%Z) _ _ T) as M.
 rewrite !sum_mark in M. unfold mass in M;lia.
Qed.

Lemma book_counts15 L : Regular 3 L -> length L=15 -> covers15 L leaves15 ->
 In (counts15 L) lists15.
Proof.
 intros G N C. destruct (reindex _ _ G N (fun K Y=>proj1 (totals15 K Y)) C)
   as (K&g&h&I&J&V&S&R1&R2).
 rewrite (same_counts15 _ _ _ _ J S R1 R2). pose proof check_counts as H.
 rewrite forallb_forall in H. specialize (H _ I).
 unfold listed15 in H;destruct (in_dec _ _ _);[auto|discriminate].
Qed.
