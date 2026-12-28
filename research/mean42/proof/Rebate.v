Require Export SplitCost.
Import ListNotations. Local Open Scope Z_scope.
Lemma incidence_budget n F : Regular n F ->
 tally (deg F) (points F)=Z.of_nat n*mass F.
Proof.
 intro U. transitivity (tally (fun x=>tally (fun A=>if memb x A then 1 else 0) F) (points F)).
 - apply sum_same. intros x I. rewrite sum_mark. unfold deg,starF. ring.
 - rewrite tally_exchange. apply tally_const. intros A I.
   rewrite (incidence_tally n F A (fun _=>1)) by assumption.
   rewrite (tally_const _ _ 1) by auto. unfold mass. rewrite (proj1 (member_size _ _ U _ I)). ring.
Qed.
Lemma total_value F : Regular 4 F ->
 18*total_meetings F+2*mass F <= tally (value F) (points F).
Proof.
 intro U. unfold value. rewrite <- (lift_exact 4 _ _ U).
 unfold total_meetings,pairsum.
 assert (G:forall L,incl L F -> 18*tally (fun R=>mass (Meeting R F)) L +2*mass L <=
     tally (fun A=>tally (kernel (lift token) A) F) L).
 { induction L as [|A L IH];intros J;[reflexivity|].
   specialize (IH (fun x I=>J _ (or_intror I))). pose proof (token_row _ _ U (J A (in_eq _ _))).
   cbn [tally]. unfold mass in *. cbn [length]. lia. }
 apply G,incl_refl.
Qed.
Definition unit_price (_:nat) := 1.
Lemma squares n F : Regular n F ->
  pairsum (lift unit_price) F=square_sum F.
Proof.
 intro U. rewrite (lift_exact n _ _ U). unfold square_sum. apply sum_same. intros x I.
 assert (M:mass (Lx x F)=deg F x) by (unfold deg,mass;rewrite Lx_eq,map_length;auto).
 unfold pairsum. rewrite (tally_const _ _ (deg F x));[rewrite M;auto|].
 intros A J. rewrite (tally_const _ _ 1) by reflexivity. rewrite M;lia.
Qed.
Lemma inner3 A L : length A=3%nat -> NoDup A ->
 tally (kernel token A) L + 3*tally (kernel (lift unit_price) A) L =
 12*mass L+6*mass (miss A L)+2*Z.of_nat (ct L A A).
Proof.
 intros S N. induction L as [|B L IH];[reflexivity|]. rewrite cnt_cons.
 unfold mass,miss,DisjointFrom in *. cbn [tally length filter]. unfold kernel at 1 3.
 pose proof (NoDup_incl_length (@inter_NoDup A B N) (@inter_Subset_l A B)) as D.
 assert (E:face A A B=true <-> length (inter A B)=3%nat).
 { rewrite face_spec. split.
   - intros J. rewrite (length_seteq_NoDup _ _ (@inter_NoDup A B N) N J);auto.
   - intros J. apply Subset_eq_length_SetEq;[apply inter_NoDup,N|apply inter_Subset_l|lia]. }
 destruct (disjointb A B) eqn:K.
 - apply disjointb_correct in K. rewrite (@Disjoint_inter_empty _ _ K) in E |- *.
   assert (P:face A A B=false) by (apply Bool.not_true_iff_false;rewrite E;discriminate).
   rewrite P. cbn [length bit]. change (token 0) with 18. change (lift unit_price 0) with 0. lia.
 - apply disjointb_false_iff in K as (x&J&M). assert (I:In x (inter A B)) by (apply in_inter_iff;auto).
   destruct (inter A B) as [|a [|b [|c [|d r]]]];[contradiction| | | |cbn in D;lia];
   destruct (face A A B);cbn [length bit] in *;try (exfalso;intuition discriminate);
     unfold token,lift,unit_price,sign in *;cbn [length Nat.sub];lia.
Qed.
Lemma fixed_self3 L A : Regular 3 L -> In A L -> ct L A A=1%nat.
Proof.
 intro H. intros I. destruct (member_size _ _ H A I) as [S N].
 assert (Q:In A (cell L A A)).
 { apply cell_in. split;[auto|split;intros z J;[apply in_inter_iff in J|apply in_inter_iff];tauto]. }
 assert (Y:forall B,In B (cell L A A) -> A=B).
 { intros B J. apply cell_in in J as [J [_ Z]].
   apply (@SetNoDup_setEq_eq L A B (proj1 (proj2 H)) I J).
   apply Subset_eq_length_SetEq;[exact N| |destruct (member_size _ _ H B J);lia].
   intros z K. specialize (Z _ K). apply in_inter_iff in Z;tauto. }
 assert (P:Permutation (cell L A A) [A]).
 { apply NoDup_Permutation;[apply NoDup_filter,SetNoDup_NoDup,H|repeat constructor;auto|].
   intro x. split;[intro J;left;apply Y;auto|intros [<-|[]];auto]. }
 exact (Permutation_length P).
Qed.
Lemma rebate_ceiling L : Regular 3 L ->
 pairsum token L - tally (fun x=>toll (deg L x)) (points L) <=
 15*mass L*mass L-25*mass L.
Proof.
 intro U.
 assert (K:forall H,incl H L ->
   tally (fun A=>tally (kernel token A) L) H+
   3*tally (fun A=>tally (kernel (lift unit_price) A) L) H=
   12*mass L*mass H+6*tally (fun A=>mass (miss A L)) H+2*mass H).
 { induction H as [|A H IH];intros J;[unfold mass;cbn;lia|].
   specialize (IH (fun x I=>J _ (or_intror I))). specialize (J A (in_eq _ _)).
   destruct (member_size _ _ U _ J) as [S N]. pose proof (inner3 A L S N) as E.
   rewrite (fixed_self3 L A U J) in E. cbn [tally]. unfold mass in *. cbn [length].
   rewrite Nat2Z.inj_succ. nia. }
 assert (B:pairsum token L+3*pairsum (lift unit_price) L=12*mass L*mass L+6*ordered L+2*mass L)
   by (apply K,incl_refl).
 rewrite (squares _ _ U) in B.
 assert (Q:forall P,tally (fun x=>toll (deg L x)) P=
  9*tally (deg L) P-3*tally (fun x=>deg L x*deg L x) P).
 { induction P as [|x P IH];[reflexivity|]. cbn [tally]. rewrite IH. unfold toll. ring. }
 rewrite Q,(incidence_budget _ _ U). unfold square_sum in B. pose proof (mantel 2 _ U). nia.
Qed.
Local Open Scope nat_scope.
Lemma through_map x y L :
 length (starF y (map (strip x) L))=if x=?y then 0 else length (starF y L).
Proof.
 unfold starF. induction L as [|A L IH];cbn [map filter];[destruct (x=?y);auto|].
 assert (E:memb y (strip x A)=if x=?y then false else memb y A).
 { apply boolProp. rewrite memb_true_iff,in_strip. destruct (Nat.eqb_spec x y);
   [intuition congruence|rewrite memb_true_iff;intuition congruence]. }
 rewrite E. destruct (x=?y);[auto|]. destruct (memb y A);cbn [length];lia.
Qed.
Local Open Scope Z_scope.
Lemma pair_degree F x y : deg (Lx x F) y=deg (Lx y F) x.
Proof.
 unfold deg,mass. rewrite !Lx_eq,!through_map,(Nat.eqb_sym x y).
 unfold starF. rewrite (filter_filter_comm _ _ F),(filter_filter_comm (memb x) (memb y) F).
 f_equal. destruct (y =? x)%nat;[auto|]. f_equal. apply filter_ext. intro z. apply andb_comm.
Qed.
Lemma sum_toll F y :
 tally (fun x=>toll (deg (Lx x F) y)) (points F) =
 tally (fun x=>toll (deg (Lx y F) x)) (points (Lx y F)).
Proof.
 set (L:=Lx y F).
 assert (J:incl (points L) (points F)).
 { intros x I. apply in_points in I as (B&I&K). unfold L in I. rewrite Lx_eq in I.
   apply in_map_iff in I as (A&<-&G). apply filter_In in G. apply in_strip in K.
   apply in_points. exists A;tauto. }
 set (p:=fun x=>memb x (points L)).
 assert (P:Permutation (filter p (points F)) (points L)).
 { apply NoDup_Permutation;[apply NoDup_filter,points_NoDup|apply points_NoDup|].
   intro x. unfold p. rewrite filter_In,memb_true_iff. split;[tauto|auto]. }
 rewrite <- (tsum_perm _ _ _ P).
 generalize (points F). intro B. induction B as [|x B IH];[reflexivity|].
 cbn [tally filter]. rewrite IH,pair_degree. fold L. destruct (p x) eqn:E;[reflexivity|].
 unfold p in E. apply memb_false_iff in E. rewrite (zero_deg _ _ E). unfold toll;lia.
Qed.
Print Assumptions rebate_ceiling. Print Assumptions sum_toll.
