Require Export Witness.
Import ListNotations. Local Open Scope nat_scope.
Definition box F H G c x B E :=
 Regular 4 F /\ Regular 4 H /\ In c H /\ In x c /\ In (strip x B) (singletons H c x) /\
 In E F /\ Disjoint E B /\ In x B /\ NoDup G /\ incl G F /\
 (forall R,In R G -> ~In x R /\ incl R (B++E) /\ width E R=2) /\
 (forall A,present (singletons H c x) A ->
   (exists V,In V F /\ In x V /\ incl A V) /\
   (forall R,In R G -> ~Disjoint A R)).
Definition ripe G E u v:=3<=pair G E u v.
Lemma column_le F G E u v : Regular 4 F -> In E F -> NoDup G -> incl G F ->
 In u E -> In v E -> u<>v -> pair G E u v<=3.
Proof.
 intros U I N J A B C;eapply Nat.le_trans;[|exact (pair_cap _ _ _ _ U I A B C)].
 unfold pair,ct. apply NoDup_incl_length;[apply NoDup_filter,N|].
 intros R H;apply cell_in in H as [H T];apply cell_in;auto.
Qed.
Lemma ripe_excludes F H G c x B E u v : box F H G c x B E ->
 In u E -> In v E -> u<>v -> ripe G E u v ->
 forall A,present (singletons H c x) A -> In u A -> In v A -> False.
Proof.
 intros (U&J&I&X&S&T&D&Y&N&L&M&P) W Z R O A AA Au Av.
 destruct (P _ AA) as [(V&V1&V2&V3) _].
 destruct AA as (A'&I'&A1). pose proof (apart_inter 2 _ _ (Lx_reg _ _ J) (link_in _ _ _ I X) _ _ I' S) as K.
 rewrite <-disjointb_correct,Bool.not_true_iff_false,disjointb_false_iff in K.
 destruct K as (b&B1&B2). apply (proj2 A1) in B1. apply in_strip in B2 as [B2 B3].
 assert (Nx:~In x E) by (intro G1;apply (D _ G1 Y)).
 assert (Nb:~In b E) by (intro G1;apply (D _ G1 B2)).
 assert (E1:SetEq [x;b;u;v] V).
 { apply Subset_eq_length_SetEq.
   - repeat constructor;simpl;intuition congruence.
   - intros t [<-|[<-|[<-|[<-|[]]]]];auto.
   - rewrite (proj1 (member_size _ _ U _ V1));auto. }
 assert (VG:In V (cell F E [u;v])).
 { apply cell_in;split;auto. apply equiv;intro t;rewrite in_inter_iff,<- (proj1 (equiv _ _) E1).
   simpl;intuition congruence. }
 assert (DV:NoDup (V::cell G E [u;v])).
 { constructor;[intro K;apply cell_in in K as [K _];exact (proj1 (M _ K) V2)|apply NoDup_filter,N]. }
 assert (LV:incl (V::cell G E [u;v]) (cell F E [u;v])).
 { intros t [<-|K];auto;apply cell_in in K as [K K1];apply cell_in;auto. }
 pose proof (NoDup_incl_length DV LV). pose proof (pair_cap _ _ _ _ U T W Z R).
 unfold ripe,pair,ct in *;cbn [length] in H0;lia.
Qed.
Lemma column_hit F H G c x B E u v : box F H G c x B E -> In u E -> In v E ->
 u<>v -> ripe G E u v ->
 forall A b,present (singletons H c x) A ->
 (forall z,In z A -> In z (strip x B) -> z=b) -> In u A \/ In v A.
Proof.
 intros (U&J&I&X&S&T&D&Y&N&L&M&P) W Z R O A b AA Q.
 destruct (in_dec Nat.eq_dec u A),(in_dec Nat.eq_dec v A);auto. exfalso.
 assert (V:forall t,In t (cell G E [u;v]) -> In b t /\ In b B /\ b<>x).
 { intros t K. apply cell_in in K as [K [K1 K2]]. destruct (M t K) as [K3 [K4 _]].
   pose proof (proj2 (P _ AA) t K) as H1.
   rewrite <-disjointb_correct,Bool.not_true_iff_false,disjointb_false_iff in H1.
   destruct H1 as (z&Z1&Z2). specialize (K4 _ Z2). apply in_app_iff in K4.
   assert (H2:In z B).
   { destruct K4;auto. specialize (K1 z ltac:(apply in_inter_iff;auto)). simpl in K1;intuition congruence. }
   specialize (Q _ Z1 ltac:(apply in_strip;intuition congruence));subst b;intuition congruence. }
 unfold ripe,pair,ct in O.
 assert (IB:In b B).
 { destruct (cell G E [u;v]) as [|t l];[simpl in O;lia|apply (proj1 (proj2 (V _ (in_eq _ _))))]. }
 assert (NB:~In b E) by (intro J1;apply (D _ J1 IB)).
 pose proof (@top_link_degree_at_most_two 4 F [b;u;v] ltac:(lia) (proj1 U) (proj1 (proj2 U))
    ltac:(repeat constructor;simpl;intuition congruence) eq_refl (proj2 (proj2 U))) as Bound.
 assert (B1:incl (cell G E [u;v]) (filter (containsb [b;u;v]) F)).
 { intros t K. destruct (V _ K) as [K1 _]. apply cell_in in K as [K [_ K2]].
   apply filter_In;split;auto. apply containsb_true_iff;intros z [<-|K3];auto.
   specialize (K2 _ K3);apply in_inter_iff in K2;tauto. }
 pose proof (NoDup_incl_length (NoDup_filter _ N) B1).
 unfold Spread.deg in Bound. unfold cell in O;lia.
Qed.
