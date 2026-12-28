(** H represents the triples disjoint from one tetrahedral face.
    J is the trace of another face. Exterior triples meeting just one
    vertex of the tetrahedron must cover everything missed by J. *)
Require Export Tetra.
Import ListNotations. Local Open Scope nat_scope.
Definition routes H J :=
 filter (fun t=>disjf J t && forallb (fun A=>negb (disjf J A && disjf t A)) H) (openTr H).
Definition short_routes H J :=
 let R:=routes H J in
 ((length R <=? 2) && forallb (fun t=>length t =? 2) R) ||
 existsb (fun y=>(2<=?length (starF y H)) && forallb (memb y) R) (points H).
Definition test_routes K :=
 if 6<=?length K then
 let H:=fam K in forallb (fun J=> (1<?length J) || short_routes H J) (openTr H)
 else true.
Lemma all_routes : forallb test_routes catalogue=true.
Proof. exact (eq_refl true <: forallb test_routes catalogue=true). Qed.
Lemma read_routes K J : In K catalogue -> 6<=length K ->
 In J (openTr (fam K)) -> length J<=1 -> short_routes (fam K) J=true.
Proof.
 intros I N M D. pose proof all_routes as G. rewrite forallb_forall in G.
 specialize (G K I). unfold test_routes in G. rewrite (proj2 (Nat.leb_le _ _) N),forallb_forall in G.
 specialize (G J M). apply orb_true_iff in G as [G|G];[apply Nat.ltb_lt in G;lia|auto].
Qed.
Lemma star_six L x : Regular 3 L -> length (starF x L)<=6.
Proof.
 intro U. destruct (reg_link _ _ [x] U ltac:(repeat constructor;auto)) as [G [D M]].
 rewrite <- (map_length (strip x)),<-Lx_eq.
 destruct (le_dec (length (Lx x L)) 6);auto.
 exfalso; apply M,f_2_3_upper;auto. change (7<=length (Lx x L)). lia.
Qed.
Lemma two_lift L Y H x : Distinct H -> SubFamilySetEq H (miss Y L) ->
 2<=length (starF x H) -> 2<=length (starF x (miss Y L)).
Proof.
 intros D P N.
 assert (K:exists A B,In A H /\ In B H /\ In x A /\ In x B /\ A<>B).
 { pose proof (NoDup_filter (memb x) (SetNoDup_NoDup D)) as U. fold (starF x H) in U.
   destruct (starF x H) as [|A [|B T]] eqn:E;try (cbn in N;lia).
   assert (I:In A (starF x H)) by (rewrite E;left;auto).
   assert (J:In B (starF x H)) by (rewrite E;right;left;auto).
   apply filter_In in I as [I X]. apply filter_In in J as [J Z].
   apply memb_true_iff in X,Z. inversion U as [|? ? M ?].
   exists A,B. repeat split;auto. intro F;apply M;left;auto. }
 destruct K as (A&B&I&G&X&Z&V). destruct (P _ I) as (C&J&W). destruct (P _ G) as (R&Q&S).
 assert (T:C<>R).
 { intro E. subst R. apply V. apply (@SetNoDup_setEq_eq H A B D I G).
   eapply SetEq_trans;[exact W|apply SetEq_sym,S]. }
 assert (N1:NoDup [C;R]) by (repeat constructor;simpl;intuition congruence).
 apply (NoDup_incl_length N1). intros B1 [<-|[<-|[]]];apply filter_In;split;auto;apply memb_true_iff;
 [apply (proj1 W)|apply (proj1 S)];auto.
Qed.
Lemma routes_cap L Y H J M : Regular 3 L -> Distinct H ->
 SubFamilySetEq H (miss Y L) -> short_routes H J=true ->
 NoDup M -> incl M (touch Y L) ->
 (forall S, In S M -> In (project H S) (routes H J)) -> length M<=4.
Proof.
 intros U D C K N P G. unfold short_routes in K. cbv zeta in K.
 apply orb_true_iff in K as [K|K].
 - apply andb_true_iff in K as [K T]. apply Nat.leb_le in K. rewrite forallb_forall in T.
   assert (E:forall t,In t (routes H J) ->
     length (filter (fun S=>seteqf t (project H S)) M)<=2).
   { intros t I. specialize (T _ I). apply Nat.eqb_eq in T.
     unfold routes in I. apply filter_In in I as [I _]. apply filter_In in I as [I _].
     destruct U as (U&D1&F). eapply Nat.le_trans;[|exact (@top_link_degree_three_uniform L t U D1
       (subs_le_elem_NoDup 2 _ _ (points_NoDup H) I) T F)].
     apply NoDup_incl_length;[apply NoDup_filter,N|].
     intros S W. apply filter_In in W as [W B]. apply seteqf_correct in B.
     apply filter_In. split;[apply P,in_Meeting in W;tauto|apply containsb_true_iff].
     intros x X. apply (proj1 B) in X. apply in_tr in X;tauto. }
   assert (F:forall X R, NoDup X -> incl X M -> (forall S,In S X -> In (project H S) R) ->
     incl R (routes H J) -> length X<=2*length R).
   { intros X R. revert X. induction R as [|t R IH];intros X NX A B Z.
     - destruct X;[auto|specialize (B _ (in_eq _ _));contradiction].
     - set (p:=fun S=>seteqf t (project H S)).
       pose proof (E _ (Z _ (in_eq _ _))) as L1.
       assert (L2:length (filter p X)<=2).
       { eapply Nat.le_trans;[|exact L1]. apply NoDup_incl_length;[apply NoDup_filter,NX|].
         intros S W. apply filter_In in W as [W O]. apply filter_In. split;[apply A,W|exact O]. }
       specialize (IH (filter (fun s=>negb (p s)) X)).
       assert (L3:length (filter (fun s=>negb (p s)) X)<=2*length R).
       { apply IH;[apply NoDup_filter,NX| | |].
         - intros S W;apply filter_In in W;apply A;tauto.
         - intros S W. apply filter_In in W as [W W1]. specialize (B S W).
           destruct B as [B|B];auto. unfold p in W1. rewrite B in W1.
           rewrite (proj2 (seteqf_correct _ _) (SetEq_refl _)) in W1;discriminate.
         - intros s W;apply Z;right;auto. }
       pose proof (filter_length p X). cbn [length];lia. }
   specialize (F M _ N (incl_refl _) G (incl_refl _));lia.
 - apply existsb_exists in K as (y&_&V). rewrite andb_true_iff,Nat.leb_le,forallb_forall in V.
   destruct V as [A B]. pose proof (two_lift _ _ _ _ D C A) as W.
   assert (I:incl (M++starF y (miss Y L)) (starF y L)).
   { intros S E. apply in_app_iff in E as [E|E].
     - apply filter_In. split;[apply P,in_Meeting in E;tauto|].
       specialize (B _ (G S E)). apply memb_true_iff,in_tr in B. apply memb_true_iff;tauto.
     - apply filter_In in E as [E Z]. apply in_DisjointFrom in E. apply filter_In;tauto. }
   assert (ND:NoDup (M++starF y (miss Y L))).
   { apply NoDup_app_disjoint;[auto|apply NoDup_filter,NoDup_filter,SetNoDup_NoDup,U|].
     intros S E Z. apply filter_In in Z as [Z _]. apply P,in_Meeting in E. apply in_DisjointFrom in Z;tauto. }
   pose proof (NoDup_incl_length ND I) as A1. rewrite app_length in A1.
   pose proof (star_six _ y U);lia.
Qed.
