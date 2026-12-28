Require Export Dense HeavyTable.
Import ListNotations. Local Open Scope nat_scope.
Definition heavy F x := 19 <=? length (starF x F).
Definition mark19 F x := if heavy F x then 1%Z else 0%Z.
Lemma charged_point F R x : Regular 4 F -> In R F -> In x R ->
 (mark19 F x<=Z.of_nat (unit9 (marked F R x) (k F R x)))%Z.
Proof.
 intros U I X. unfold mark19,heavy. destruct (Nat.leb_spec 19 (length (starF x F)));[|lia].
 destruct (peak19 F R x U I X H) as [A B]. unfold unit9. rewrite A,(proj2 (Nat.leb_le _ _) B). reflexivity.
Qed.
Lemma row19 F R : Regular 4 F -> In R F -> (tally (mark19 F) R<=2)%Z.
Proof.
 intros U I. destruct (ordered_frame _ _ U I) as (a&b&c&d&m&H&P&O&L).
 destruct (canon (raw F R a b c d)) as (f&N&K).
 pose proof (high_rule _ _ _ (get_compatible _ _ _ _ _ _ _ _ U I H O L N K)) as B.
 destruct (recover _ _ _ _ _ _ _ U I H N) as (KA&KB&KC&KD&_).
 unfold expensive in B. destruct O as (M1&M2&M3&M4).
 rewrite KA,KB,KC,KD,M1,M2,M3,M4 in B. frame_split H.
 pose proof (charged_point F R a U I ltac:(apply inside;auto)).
 pose proof (charged_point F R b U I ltac:(apply inside;auto)).
 pose proof (charged_point F R c U I ltac:(apply inside;auto)).
 pose proof (charged_point F R d U I ltac:(apply inside;auto)).
 rewrite (tsum_perm _ _ _ P). cbn [tally];lia.
Qed.
Local Open Scope Z_scope.
Definition above18 F := filter (heavy F) (points F).
Definition rest18 F := filter (fun x=>negb (heavy F x)) (points F).
Theorem heavy_budget F : Regular 4 F -> tally (Energy.deg F) (above18 F)<=2*mass F.
Proof.
 intro U.
 assert (A:tally (Energy.deg F) (above18 F) =
    tally (fun x=>tally (fun R=>if memb x R then mark19 F x else 0) F) (points F)).
 { unfold above18. generalize (points F). intro L. induction L as [|x L IH];[auto|].
   cbn [filter tally]. rewrite sum_mark,<-IH. unfold mark19,Energy.deg,starF.
   destruct (heavy F x);cbn [tally];ring. }
 rewrite A,tally_exchange,Z.mul_comm. apply sum_below. intros R I.
 rewrite (incidence_tally 4 _ _ _ U I). apply row19;auto.
Qed.
Theorem at_most_seven F : Regular 4 F -> length F=69%nat -> mass (above18 F)<=7.
Proof.
 intros U L. pose proof (heavy_budget _ U).
 assert (D:19*mass (above18 F)<=tally (Energy.deg F) (above18 F)).
 { rewrite <- (tally_const (above18 F) (fun _=>19) 19 ltac:(auto)).
   apply sum_lte. intros x I. apply filter_In in I as [_ I]. apply Nat.leb_le in I. unfold Energy.deg,mass;lia. }
 unfold mass in *. rewrite L in *. lia.
Qed.
Check heavy_budget. Print Assumptions heavy_budget.
Check at_most_seven. Print Assumptions at_most_seven.
