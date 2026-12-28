Require Export Parity.
Import ListNotations. Local Open Scope nat_scope.

(* At a point x the graph of singleton intersections is triangle free.
   Its maximum-degree neighbourhood is an independent set. *)
Lemma neighbour_side L A B : Regular 3 L -> In A L -> In B (miss A L) ->
 num B L <= length (touch A L).
Proof.
 intros U I J. apply NoDup_incl_length;[apply NoDup_filter,SetNoDup_NoDup,U|].
 intros C X. pose proof X as Y. apply in_DisjointFrom in Y as [M E].
 apply in_Meeting. split;[exact M|]. intro Z.
 apply (apart_inter 2 L A U I B C J);[apply in_DisjointFrom;split;auto|exact E].
Qed.
Definition pressure F x R :=
 if memb x R then (2*Z.of_nat (s F R x) - mass (starF x F))%Z else 0%Z.
Lemma sum_below {A} (f:A->Z) L b : (forall z, In z L -> (f z<=b)%Z) ->
 (tally f L<=mass L*b)%Z.
Proof.
 unfold mass. induction L as [|a L IH];intros H;[cbn;lia|].
 specialize (IH (fun z J=>H z (or_intror J))).
 specialize (H a (or_introl eq_refl)). cbn [tally length]. rewrite Nat2Z.inj_succ. lia.
Qed.
Lemma sum_pressure F x : Regular 4 F -> In x (points F) ->
 (tally (pressure F x) F <= - (mass (starF x F) - 2*Z.of_nat (mx F x))^2)%Z.
Proof.
 intros U I. apply in_points in I as (A&I&J).
 pose proof (link_in x F A I J) as K. pose proof (Lx_reg x F U) as T.
 destruct (choose_win (Lx x F) ltac:(intro E;rewrite E in K;contradiction)) as [Y W].
 set (p:= fun R=>disjointb Y (strip x R)).
 set (B:=filter p (starF x F)). set (C:=filter (fun a=>negb (p a)) (starF x F)).
 set (D:=filter (fun a=>negb (memb x a)) F).
 assert (P:Permutation F (B++C++D)).
 { eapply Permutation_trans;[apply (part_perm (memb x))|].
   rewrite app_assoc. apply Permutation_app_tail,part_perm. }
 assert (M:length B=num Y (Lx x F)) by (exact (pulled (disjointb Y) x F)).
 assert (N:length C=length (touch Y (Lx x F))) by
      (exact (pulled (fun a=>negb (disjointb Y a)) x F)).
 assert (E:length (starF x F)=length B+length C).
 { rewrite M,N,dec_sum,Lx_eq,map_length;auto. }
 assert (G:forall R,In R B -> (pressure F x R <= mass C-mass B)%Z).
 { intros R H. apply filter_In in H as [H Q]. apply filter_In in H as [H Z].
   assert (L:=link_in x F R H (proj1 (memb_true_iff _ _) Z)).
   assert (V:In (strip x R) (miss Y (Lx x F))) by (apply filter_In;auto).
   pose proof (neighbour_side _ _ _ T (proj1 W) V).
   unfold pressure,s,mass. rewrite Z. lia. }
 assert (H:forall R,In R C -> (pressure F x R <= mass B-mass C)%Z).
 { intros R H. apply filter_In in H as [H Q]. apply filter_In in H as [H Z].
   pose proof (proj2 W _ (link_in x F R H (proj1 (memb_true_iff _ _) Z))).
   unfold pressure,s,mass. rewrite Z. lia. }
 assert (V:forall R,In R D -> (pressure F x R<=0)%Z).
 { intros R H1. apply filter_In in H1 as [_ Z]. apply negb_true_iff in Z.
   unfold pressure. rewrite Z;lia. }
 rewrite (tsum_perm _ _ _ P),!tsum_app.
 pose proof (sum_below _ _ _ G). pose proof (sum_below _ _ _ H).
 pose proof (sum_below _ _ _ V).
 assert (X:mass B=Z.of_nat (mx F x)).
 { unfold mx,mass. rewrite (peak_eq _ _ W),M. reflexivity. }
 assert (Y0:mass (starF x F)=(mass B+mass C)%Z) by (unfold mass;lia).
 rewrite Y0,<-X. nia.
Qed.
Print Assumptions sum_pressure.
