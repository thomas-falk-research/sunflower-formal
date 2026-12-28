(** Every cut of a regular graph has at most four edges. This is the
    two-petal matching bound on the bipartite subgraph of the cut. *)
Require Export SixEdges FaceDebit.
Import ListNotations. Local Open Scope nat_scope.

Definition crossing (R A:row) :=
 exists a b, In a R /\ ~In b R /\ forall x,In x A <-> x=a \/ x=b.

Lemma cross_small G R : Regular 2 G -> Intersecting G ->
 (forall A,In A G -> crossing R A) -> length G<=2.
Proof.
 intros U H P. destruct G as [|A L];[cbn;lia|]. set (G:=A::L) in *.
 destruct (P A (in_eq _ _)) as (a&b&X&Y&K).
 assert (meet:forall S,In S G -> In a S \/ In b S).
 { intros S I. pose proof (H A S (in_eq _ _) I) as W.
   rewrite <-disjointb_correct,Bool.not_true_iff_false,disjointb_false_iff in W.
   destruct W as (x&J&T). apply K in J. destruct J as [-> | ->];auto. }
 assert (either:(forall S,In S G -> In a S) \/ (forall S,In S G -> In b S)).
 { destruct (forallb (memb a) G) eqn:E.
   - left. rewrite forallb_forall in E. intros S I;apply memb_true_iff,E,I.
   - right. apply first_fail in E as (B&I&N). apply memb_false_iff in N.
     intros C J. destruct (in_dec Nat.eq_dec b C) as [V|V];auto. exfalso.
     assert (B1:In b B) by (specialize (meet B I);tauto).
     assert (C1:In a C) by (specialize (meet C J);tauto).
     pose proof (H B C I J) as W.
     rewrite <-disjointb_correct,Bool.not_true_iff_false,disjointb_false_iff in W.
     destruct W as (x&D&F). destruct (P B I) as (u&v&S&T&Z).
     destruct (P C J) as (r&s&M&O&Q).
     assert (x<>a) by congruence. assert (x<>b) by congruence.
     apply Z in D,B1. apply Q in F,C1. intuition congruence. }
 assert (bound:forall x,(forall S,In S G -> In x S) -> length G<=2).
 { intros x M. eapply Nat.le_trans;[|exact (pair_graph_cap G x U)].
   apply NoDup_incl_length;[apply SetNoDup_NoDup,U|].
   intros S I. apply filter_In;split;auto. apply memb_true_iff,M,I. }
 destruct either as [E|E];[apply (bound a E)|apply (bound b E)].
Qed.

Lemma degree_cons A G x :
 Energy.deg (A::G) x=(Energy.deg G x+if memb x A then 1 else 0)%Z.
Proof.
 unfold Energy.deg,starF,mass. cbn [filter]. destruct (memb x A);cbn [length];lia.
Qed.
Lemma cut_count G R : NoDup R -> (forall A,In A G -> crossing R A) ->
 tally (Energy.deg G) R=mass G.
Proof.
 intros D. induction G as [|A G IH];intro P.
 - transitivity (0 * mass R)%Z;[apply tally_const;intros;reflexivity|unfold mass;cbn;lia].
 - specialize (IH (fun B J=>P _ (or_intror J))).
   destruct (P A (in_eq _ _)) as (a&b&X&Y&K).
   transitivity (tally (fun x=>(Energy.deg G x+if Nat.eqb a x then 1 else 0)%Z) R).
   + apply sum_same. intros x I. rewrite degree_cons.
     assert (E:memb x A=(a=?x)).
     { apply boolProp. rewrite memb_true_iff,K,Nat.eqb_eq. intuition congruence. }
     rewrite E;auto.
   + rewrite add_tally,IH,sum_mark.
     assert (E:length (filter (Nat.eqb a) R)=1).
     { destruct (in_split _ _ X) as (B&C&M). rewrite M in *.
       assert (T:filter (Nat.eqb a) (B++a::C)=[a]).
       { assert (H:~In a (B++C)) by exact (proj2 (NoDup_remove _ _ _ D)).
         assert (W:filter (Nat.eqb a) (B++C)=[]).
         { destruct (filter (Nat.eqb a) (B++C)) as [|v T] eqn:J;auto.
           assert (V:In v (filter (Nat.eqb a) (B++C))) by (rewrite J;apply in_eq).
           apply filter_In in V as [V Q]. apply Nat.eqb_eq in Q;congruence. }
         rewrite filter_app in W. apply app_eq_nil in W as [W Z].
         rewrite filter_app,W. cbn [filter]. rewrite Nat.eqb_refl,Z;auto. }
       rewrite T;auto. }
     unfold mass. rewrite E. cbn [length];lia.
Qed.
Theorem bipartite_four G R : Regular 2 G -> NoDup R ->
 (forall A,In A G -> crossing R A) -> length G<=4.
Proof.
 intros U D P. destruct (le_dec (length G) 4);auto. exfalso.
 assert (S:forall A,In A G -> length (touch A G)=3 /\ length G=5).
 { intros A I.
   assert (V:length (miss A G)<=2).
   { apply (cross_small _ R (reg_filter _ _ _ U) (apart_inter 1 G A U I)).
     intros B J. apply P. apply in_DisjointFrom in J;tauto. }
   pose proof (short_touch _ _ U I). pose proof (dec_sum A G). unfold num in *;lia. }
 assert (J:exists A, In A G) by (destruct G;[cbn in *;lia|eauto using in_eq]).
 destruct J as [A I]. pose proof (proj2 (S _ I)) as L.
 assert (E:forall x, Energy.deg G x=0%Z \/ Energy.deg G x=2%Z).
 { intro x. unfold Energy.deg,mass. destruct (starF x G) as [|B M] eqn:K;[left;auto|].
   right. assert (H:In B (starF x G)) by (rewrite K;apply in_eq).
   destruct (star_member _ _ _ H) as [Q W].
   pose proof (proj1 (member_size _ _ U _ Q)) as N.
   destruct B as [|a [|b [|c T]]];try discriminate.
   pose proof (touching_ends _ _ _ Q). pose proof (proj1 (S _ Q)).
   pose proof (pair_graph_cap G a U). pose proof (pair_graph_cap G b U).
   rewrite <-K. destruct W as [<-|[<-|[]]];lia. }
 assert (V:forall X,exists z:Z,tally (Energy.deg G) X=(2*z)%Z).
 { induction X as [|x X [z H]];[exists 0%Z;auto|]. cbn [tally].
   destruct (E x) as [B|B];[exists z|exists (z+1)%Z];lia. }
 destruct (V R) as [z T]. rewrite (cut_count G R D P) in T. unfold mass in T. change (Z.of_nat (length G)=2*z)%Z in T. rewrite L in T. change (5=2*z)%Z in T. lia.
Qed.
Print Assumptions bipartite_four.
