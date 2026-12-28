Require Export Correction.
Import ListNotations. Local Open Scope Z_scope.
Theorem bonus_split F x y : Regular 4 F -> In x (points F) -> splitb F x=true ->
 0<=tally (fun R=>bonus F R x y) (starF x F).
Proof.
 intros U I E. apply in_points in I as (A&I&J).
 pose proof (link_in _ _ _ I J) as K. pose proof (Lx_reg x F U) as T.
 pose proof (proj1 (split_spec _ _) E) as G.
 pose proof (separate_blocks _ _ T K G) as O.
 set (Y:=strip x A) in *. set (p:=fun R=>disjointb Y (strip x R)).
 set (C:=filter p (starF x F)). set (D:=filter (fun R=>negb (p R)) (starF x F)).
 assert (X:map (strip x) C=miss Y (Lx x F)) by (exact (pull_rows (disjointb Y) x F)).
 assert (Z:map (strip x) D=touch Y (Lx x F)) by (exact (pull_rows (fun B=>negb (disjointb Y B)) x F)).
 assert (P:PB 3 (map (strip x) C)) by (rewrite X;apply (apart_PB 2 _ _ T K)).
 assert (Q:PB 3 (map (strip x) D)).
 { rewrite Z. assert (R:Regular 3 (touch Y (Lx x F))) by (apply reg_filter,T).
   destruct R as (W&H&V). split;[auto|]. split;[auto|]. split;[apply G,K|auto]. }
 assert (W:forall R, In R (starF x F) -> In (strip x R) (Lx x F)) by
   (intros;rewrite Lx_eq;apply in_map;auto).
 assert (L:0<=tally (fun R=>bonus F R x y) C).
 { apply (correction F x y _ U E);[intros R V;apply filter_In in V;tauto|auto|].
   intros R V. apply filter_In in V as [V B]. rewrite X. unfold view.
   destruct (O _ (W _ V)) as [(_&_&H)|(H&_)];[auto|].
   apply filter_In in H as [_ H]. unfold p in B. rewrite B in H;discriminate. }
 assert (N:0<=tally (fun R=>bonus F R x y) D).
 { apply (correction F x y _ U E);[intros R V;apply filter_In in V;tauto|auto|].
   intros R V. apply filter_In in V as [V B]. rewrite Z. unfold view.
   destruct (O _ (W _ V)) as [(H&_)|(_&_&H)];[|auto].
   apply filter_In in H as [_ H]. unfold p in B. rewrite H in B;discriminate. }
 assert (M:Permutation (starF x F) (C++D)) by apply part_perm.
 rewrite (tsum_perm _ _ _ M),tsum_app. lia.
Qed.
Definition extra_fee F R x :=
 tally (fun y=>if splitb F y then 0 else bonus F R x y) R.
Definition improved F R x :=
 if splitb F x then Ledger.fee F (splitb F) R x + extra_fee F R x
 else -149.
Definition invoice F x := tally (fun R=>improved F R x) (starF x F).
Lemma off_row F R x y : ~In y R -> bonus F R x y=0.
Proof.
 intro H. pose proof (part_perm (splitb F) R) as P.
 fold (sorted_by (splitb F) R) in P.
 assert (N:~In y (strip x (sorted_by (splitb F) R))).
 { intro G. apply in_strip in G. apply H. eapply Permutation_in;[apply Permutation_sym;exact P|tauto]. }
 unfold bonus. destruct (splitb F x);[|reflexivity].
 destruct (strip x (sorted_by (splitb F) R)) as [|b [|c [|d [|z X]]]];try reflexivity.
 unfold bump,at_slot. simpl In in N. destruct (Nat.eqb_spec y d),(Nat.eqb_spec y c),(Nat.eqb_spec y b);intuition congruence.
Qed.
Lemma extra_total F x : Regular 4 F -> In x (points F) -> splitb F x=true ->
 0<=tally (fun R=>extra_fee F R x) (starF x F).
Proof.
 intros U I T. set (w:=fun R y=>if splitb F y then 0 else bonus F R x y).
 assert (E:forall R,In R (starF x F) -> extra_fee F R x=tally (w R) (points F)).
 { intros R J. apply filter_In in J as [J _]. change (tally (w R) R=tally (w R) (points F)).
   rewrite <- (incidence_tally 4 F R (w R) U J). apply sum_same. intros y G.
   destruct (memb y R) eqn:M;[auto|]. apply memb_false_iff in M.
   unfold w. rewrite off_row by auto. destruct (splitb F y);auto. }
 rewrite (sum_same _ _ _ E),tally_exchange.
 assert (K:forall L,0<=tally (fun y=>tally (fun R=>w R y) (starF x F)) L).
 { induction L as [|y L IH];[reflexivity|]. cbn [tally]. unfold w at 1.
   destruct (splitb F y).
   - rewrite (tally_const _ _ 0) by auto. lia.
   - pose proof (bonus_split _ _ y U I T). lia. }
 apply K.
Qed.
Lemma invoice_active F x : Regular 4 F -> In x (points F) -> splitb F x=true ->
 240*(Energy.deg F x-14)<=invoice F x.
Proof.
 intros U I E. pose proof (account_split _ _ U I E) as L. pose proof (extra_total _ _ U I E).
 unfold invoice,improved. rewrite E,add_tally. unfold account in L. lia.
Qed.
Lemma invoice_other F x : splitb F x=false -> invoice F x= -149*Energy.deg F x.
Proof. intro E. apply tally_const. intros R I. unfold improved. rewrite E;reflexivity. Qed.
Print Assumptions invoice_active.
