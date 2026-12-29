(** Tightness in the first of the three degree-sensitive schedules.
    All equalities here follow from A alone, before any new exclusions. *)
Require Import Remaining MixABound.
Import ListNotations. Local Open Scope Z_scope.

Lemma tight_sum {X} (f:X->Z) L :
 (forall x,In x L -> 0<=f x) -> tally f L=0 ->
 forall x,In x L -> f x=0.
Proof.
 induction L as [|a L IH];intros P T x I;[contradiction|].
 assert (Q:forall y,In y L -> 0<=f y) by (intros;apply P;right;auto).
 pose proof (P a (in_eq _ _)) as A.
 pose proof (sum_lte (fun _=>0) f L Q) as B.
 rewrite (tally_const L _ 0 (fun _ _=>eq_refl)) in B.
 cbn [tally] in T. destruct I as [<-|I];[lia|apply IH;auto;lia].
Qed.

Definition point_gap F x :=
 ext_account F x + (if splitb F x then 0 else losses10 F x)
   - 600*(Energy.deg F x-14).
Definition row_gap F R := -tally (pay4 F R) R.
Lemma point_nonnegative F x : Regular 4 F -> in_band F -> In x (points F) ->
 0<=point_gap F x.
Proof.
 intros U B I. unfold point_gap. destruct (splitb F x) eqn:H.
 - pose proof (ext_account_split _ _ U B I H);lia.
 - pose proof (star_exception _ _ U B I H);lia.
Qed.
Lemma exchangeA F : Regular 4 F ->
 tally (ext_account F) (points F) = tally (fun R=>tally (pay4 F R) R) F.
Proof.
 intro U. set (w:=fun x R=>if memb x R then pay4 F R x else 0).
 assert (A:tally (ext_account F) (points F)=tally (fun x=>tally (w x) F) (points F)).
 { apply sum_same. intros x J. unfold ext_account,starF,w.
   assert (T:forall L, tally (fun R=>pay4 F R x) (filter (memb x) L)=
                         tally (fun R=>if memb x R then pay4 F R x else 0) L).
   { induction L as [|R L IH];[reflexivity|]. cbn [filter tally]. destruct (memb x R);cbn [tally];lia. }
   apply T. }
 rewrite A,tally_exchange. apply sum_same. intros R I. unfold w. apply (incidence_tally 4 F R (pay4 F R));auto.
Qed.

Theorem balanceA F : Regular 4 F ->
 tally (point_gap F) (points F) + tally (row_gap F) F =
 tally (losses10 F) (exceptions F)-600*(4*mass F-14*mass (points F)).
Proof.
 intro U.
 assert (P:forall X,tally (point_gap F) X=tally (ext_account F) X+
  tally (losses10 F) (filter (fun x=>negb (splitb F x)) X) -
  600*(tally (Energy.deg F) X-14*mass X)).
 { induction X as [|x X IH];[reflexivity|]. cbn [tally filter]. unfold point_gap at 1.
   unfold mass in *. cbn [length]. rewrite Nat2Z.inj_succ.
   destruct (splitb F x);cbn [negb tally];lia. }
 assert (N:forall L,tally (row_gap F) L= -tally (fun R=>tally (pay4 F R) R) L).
 { unfold row_gap. induction L;cbn [tally];lia. }
 rewrite P,N,(incidence_budget _ _ U),(exchangeA _ U). unfold exceptions. lia.
Qed.

Definition tight_case F := Regular 4 F /\ length F=69%nat /\ in_band F /\
 mass (points F)=18 /\ exceptional_hist F=(0,0,8,2).
Theorem zero_slack F : tight_case F ->
 (forall x,In x (points F) -> point_gap F x=0) /\
 (forall R,In R F -> tally (pay4 F R) R=0).
Proof.
 intros (U&L&B&S&H).
 pose proof (balanceA _ U) as G.
 assert (J:incl (exceptions F) (points F)) by (intros x I;apply exceptional_points in I;tauto).
 assert (D:mass F=69) by (unfold mass;rewrite L;auto).
 unfold losses10 in G. rewrite (distribution loss10 F _ B J) in G. unfold exceptional_hist in H.
 rewrite H,S,D in G. change (tally (point_gap F) (points F)+tally (row_gap F) F=0) in G.
 pose proof (point_nonnegative F) as V.
 assert (P:forall x,In x (points F) -> 0<=point_gap F x) by auto.
 assert (Q:forall R,In R F -> 0<=row_gap F R).
 { intros R M;unfold row_gap;pose proof (star_row _ _ U B M);lia. }
 pose proof (sum_lte (fun _=>0) _ _ P) as A. pose proof (sum_lte (fun _=>0) _ _ Q) as C.
 rewrite (tally_const _ _ 0 (fun _ _=>eq_refl)) in A. rewrite (tally_const _ _ 0 (fun _ _=>eq_refl)) in C.
 split;[apply tight_sum;auto;lia|].
 intros R M. pose proof (tight_sum _ _ Q ltac:(lia) R M). unfold row_gap in *;lia.
Qed.

Corollary tight15 F x : tight_case F -> In x (points F) -> splitb F x=false ->
 length (starF x F)=15%nat -> tally (fun R=>local15 F R x) (starF x F)=900.
Proof.
 intros T J E D. pose proof (proj1 (zero_slack _ T) _ J) as P.
 unfold point_gap,ext_account,pay4,charge,Energy.deg,mass,losses10 in P.
 rewrite E,D in P. cbn [Nat.leb Nat.eqb loss10] in P.
 assert (N:forall L,tally (fun R=> -local15 F R x) L= -tally (fun R=>local15 F R x) L).
 { induction L;cbn [tally];lia. }
 rewrite N in P;lia.
Qed.

Corollary tight_whole F R x : tight_case F -> In R F -> whole F R=true ->
 In x R -> charge F R x=0.
Proof.
 intros T I H X. unfold whole in H. rewrite forallb_forall in H.
 assert (V:forall y,In y R -> 0<= -pay4 F R y).
 { intros y Y. apply H,negb_true_iff in Y. unfold pay4. rewrite Y. pose proof (charge_floor F R y);lia. }
 assert (N:forall L,tally (fun y=> -pay4 F R y) L= -tally (pay4 F R) L).
 { induction L;cbn [tally];lia. }
 pose proof (tight_sum _ _ V ltac:(rewrite N,(proj2 (zero_slack _ T) _ I);lia) x X) as U.
 apply H,negb_true_iff in X. unfold pay4 in U;rewrite X in U;lia.
Qed.

Theorem tight_blocks F x A : tight_case F -> splitb F x=true -> In A F -> In x A ->
 let p:=fun R=>disjointb (strip x A) (strip x R) in
 let C:=filter p (starF x F) in
 let D:=filter (fun R=>negb (p R)) (starF x F) in
 tally (fun R=>pay4 F R x) C=target_block (length C) /\
 tally (fun R=>pay4 F R x) D=target_block (length D).
Proof.
 intros T E I J. cbv zeta. pose proof (proj1 (zero_slack _ T) x ltac:(apply in_points;exists A;auto)) as Gap.
 destruct T as (U&_). unfold point_gap in Gap. rewrite E in Gap.
 pose proof (link_in _ _ _ I J) as K. pose proof (Lx_reg x F U) as T.
 pose proof (proj1 (split_spec _ _) E) as G.
 pose proof (separate_blocks _ _ T K G) as O.
 set (Y:=strip x A) in *. set (p:=fun R=>disjointb Y (strip x R)).
 set (C:=filter p (starF x F)). set (D:=filter (fun R=>negb (p R)) (starF x F)).
 assert (X:map (strip x) C=miss Y (Lx x F)) by (exact (pull_rows (disjointb Y) x F)).
 assert (Z:map (strip x) D=touch Y (Lx x F)) by (exact (pull_rows (fun Gap=>negb (disjointb Y Gap)) x F)).
 assert (P:PB 3 (map (strip x) C)) by (rewrite X;apply (apart_PB 2 _ _ T K)).
 assert (Q:PB 3 (map (strip x) D)).
 { rewrite Z. assert (R:Regular 3 (touch Y (Lx x F))) by (apply reg_filter,T).
   destruct R as (W&H&V). split;[auto|]. split;[auto|]. split;[apply G,K|auto]. }
 assert (W:forall R, In R (starF x F) -> In (strip x R) (Lx x F)) by
   (intros;rewrite Lx_eq;apply in_map;auto).
 assert (L:target_block (length C)<=tally (fun R=>pay4 F R x) C).
 { apply (exterior_component _ _ _ U E);[intros R V;apply filter_In in V;tauto|auto|].
   intros R V. apply filter_In in V as [V B]. rewrite X. unfold view.
   destruct (O _ (W _ V)) as [(_&_&H)|(H&_)];[auto|].
   apply filter_In in H as [_ H]. unfold p in B. rewrite B in H;discriminate. }
 assert (N:target_block (length D)<=tally (fun R=>pay4 F R x) D).
 { apply (exterior_component _ _ _ U E);[intros R V;apply filter_In in V;tauto|auto|].
   intros R V. apply filter_In in V as [V B]. rewrite Z. unfold view.
   destruct (O _ (W _ V)) as [(H&_)|(_&_&H)];[|auto].
   apply filter_In in H as [_ H]. unfold p in B. rewrite H in B;discriminate. }
 assert (M:Permutation (starF x F) (C++D)) by apply part_perm.
 unfold ext_account,Energy.deg,mass in Gap.
 rewrite (tsum_perm _ _ _ M),tsum_app,(Permutation_length M),app_length in Gap.
 change (tally (fun R=>pay4 F R x) C=target_block (length C) /\
         tally (fun R=>pay4 F R x) D=target_block (length D)).
 unfold target_block in *. split;lia.
Qed.
Print Assumptions balanceA.
Print Assumptions zero_slack.
Print Assumptions tight15.
Print Assumptions tight_whole.
Print Assumptions tight_blocks.
