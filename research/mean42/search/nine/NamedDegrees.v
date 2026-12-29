(** Pair multiplicities at an exceptional centre, including zero-degree
    neighbours computed on the specified support. *)
Require Export Hist15 Catalogue15.
Import ListNotations. Local Open Scope nat_scope.
Theorem degree15_profiles F x : Regular 4 F -> In x (points F) ->
 Energy.deg F x=15%Z -> splitb F x=false ->
 In (counts15 (Lx x F)) lists15.
Proof.
 intros U I B E. unfold Energy.deg,mass in B.
 destruct (in_dec (list_eq_dec Nat.eq_dec) (counts15 (Lx x F)) lists15);auto.
 exfalso. apply (catalogue15 _ _ U I ltac:(lia) E). intro H.
 apply n,book_counts15;auto using Lx_reg. rewrite Lx_eq,map_length;lia.
Qed.

Definition zero_count F x := length (filter (fun y=>Z.eqb (qxy F x y) 0) (strip x (points F))).
Lemma zero_budget F x : In x (points F) ->
 zero_count F x + length (points (Lx x F)) + 1 = length (points F).
Proof.
 intro I. set (f:=fun y=>Z.eqb (qxy F x y) 0).
 assert (P:Permutation (filter (fun y=>negb (f y)) (strip x (points F))) (points (Lx x F))).
 { apply NoDup_Permutation;[apply NoDup_filter,(proj1 (strip_info _ _ (points_NoDup _) I))|apply points_NoDup|].
   intros y. rewrite filter_In,negb_true_iff. unfold f,qxy. rewrite Z.eqb_neq. split.
   - intros [_ J]. destruct (in_dec Nat.eq_dec y (points (Lx x F)));auto.
     exfalso. apply J,zero_deg;auto.
   - intro J. split.
     + apply in_points in J as (A&U&Y). rewrite Lx_eq in U.
       apply in_map_iff in U as (T&<-&V). apply filter_In in V as [V _].
       apply in_strip in Y. apply in_strip. split;[apply in_points;exists T;tauto|tauto].
     + pose proof (positive_degree _ _ J). unfold Energy.deg,mass. lia. }
 pose proof (filter_length f (strip x (points F))) as H.
 rewrite (Permutation_length P) in H. fold f. unfold zero_count. fold f.
 pose proof (proj2 (strip_info _ _ (points_NoDup _) I)).
 assert (0<length (points F)) by (destruct (points F);[contradiction|cbn;lia]). lia.
Qed.
Corollary zeros15 F x : Regular 4 F -> mass (points F)=18%Z -> In x (points F) ->
 Energy.deg F x=15%Z -> splitb F x=false -> In (zero_count F x) [4;5;7].
Proof.
 intros G S I D E. pose proof (degree15_profiles _ _ G I D E) as H.
 assert (T:In (length (points (Lx x F))) [13;12;12;12;10;10]).
 { change (In (length (points (Lx x F))) (map (fun r=>hd 0 r) lists15)).
   replace (length (points (Lx x F))) with (hd 0 (counts15 (Lx x F))) by
     (unfold counts15;cbn [hd];rewrite map_length;auto).
   apply in_map,H. }
 pose proof (zero_budget _ _ I). unfold mass in S. cbn in T|-*. intuition lia.
Qed.
Print Assumptions degree15_profiles.
Print Assumptions zeros15.
