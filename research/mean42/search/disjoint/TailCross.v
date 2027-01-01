(** A bound on two cross-intersecting links, with no bound on their support. *)
Require Export PathCut SixEdges.
From Sunflower Require Import PureLink.
Import ListNotations. Local Open Scope nat_scope.

Definition meet_across G H := forall r s, In r G -> In s H -> ~Disjoint r s.

Lemma pair_cover G H u v : Regular 2 G -> meet_across G H -> In [u;v] H ->
 length G<=length (starF u G)+length (starF v G).
Proof.
 intros U J I. rewrite <-app_length.
 apply NoDup_incl_length;[apply SetNoDup_NoDup,U|].
 intros r R. destruct (meet_witness _ _ (J _ _ R I)) as (x&X&[<-|[<-|[]]]);
 apply in_app_iff;unfold starF;rewrite !filter_In,!memb_true_iff;auto.
Qed.

Lemma cross_four G H : Regular 2 G -> Regular 2 H -> meet_across G H ->
 4<=length G -> length H<=2.
Proof.
 intros U V J L.
 assert (K:forall x,length (starF x H)<=1).
 { intro x. destruct (starF x H) as [|a [|b W]] eqn:E;try (simpl;lia).
   assert (X:In a H /\ In x a) by
     (rewrite <-memb_true_iff,<-filter_In;change (In a (starF x H));rewrite E;simpl;auto).
   assert (Y:In b H /\ In x b) by
     (rewrite <-memb_true_iff,<-filter_In;change (In b (starF x H));rewrite E;simpl;auto).
   destruct X as [A XA];destruct Y as [B XB].
   assert (N:a<>b).
   { assert (D:NoDup (starF x H)) by (apply NoDup_filter,SetNoDup_NoDup,V).
     rewrite E in D. apply NoDup_cons_iff in D as [D _]. intros ->;apply D;left;auto. }
   assert (P:forall r,In r H -> In x r -> exists y, y<>x /\ SetEq r [x;y]).
   { intros r R Z. destruct (member_size _ _ V _ R) as [D F].
     destruct r as [|s [|t [|z M]]];try discriminate.
     assert (s<>t) by (apply NoDup_cons_iff in F as [F _];intro Y;apply F;left;congruence).
     destruct Z as [<-|[<-|[]]];[exists t|exists s];
       unfold SetEq,Subset;simpl;intuition congruence. }
   destruct (P _ A XA) as (y&YX&AY);destruct (P _ B XB) as (z&ZX&BZ).
   assert (D:y<>z).
   { intros ->;apply N;apply (@SetNoDup_setEq_eq H a b (proj1 (proj2 V)) A B).
     split;intros w I;[apply BZ,AY|apply AY,BZ];auto. }
   set (T:=starF z (starF y G)).
   assert (C:length T<=1).
   { assert (R:Regular 2 T) by (apply reg_filter,reg_filter,U).
     assert (M:forall r,In r T -> SetEq r [y;z]).
     { intros r I. pose proof (proj1 (member_size _ _ R _ I)) as W1.
       unfold T,starF in I;rewrite !filter_In,!memb_true_iff in I. destruct I as [[_ Y] Z].
       split;[intros w H1;destruct (pair_either _ _ _ W1 Y Z D _ H1);simpl;auto|
       intros w [<-|[<-|[]]];auto]. }
     destruct T as [|r [|s B1]];try (simpl;lia). exfalso.
     assert (I:In r (r::s::B1)) by (left;auto).
     assert (O:In s (r::s::B1)) by (right;left;auto).
     assert (r=s).
     { apply (@SetNoDup_setEq_eq _ _ _ (proj1 (proj2 R)) I O).
       split;intros w H1;[apply (proj2 (M s O)),(proj1 (M r I))|apply (proj2 (M r I)),(proj1 (M s O))];auto. }
     subst s. pose proof (SetNoDup_NoDup (proj1 (proj2 R))) as ND.
     apply NoDup_cons_iff in ND as [ND _];apply ND;left;auto. }
   assert (Q:incl G (starF x G++T)).
   { intros r R. destruct (meet_witness _ _ (J _ _ R A)) as (t&F&O).
     destruct (meet_witness _ _ (J _ _ R B)) as (w&M&Z).
     apply (proj1 AY) in O;apply (proj1 BZ) in Z.
     apply in_app_iff;unfold T,starF;rewrite !filter_In,!memb_true_iff.
     destruct O as [<-|[<-|[]]],Z as [<-|[<-|[]]];auto. }
   pose proof (NoDup_incl_length (SetNoDup_NoDup (proj1 (proj2 U))) Q) as T1.
   rewrite app_length in T1. pose proof (pair_graph_cap G x U). lia. }
 destruct G as [|r G];[simpl in L;lia|].
 pose proof (proj1 (member_size _ _ U _ (in_eq _ _))) as M.
 destruct r as [|a [|b [|c R]]];try discriminate.
 assert (W:meet_across H ([a;b]::G)) by (intros r s I O D;apply (J s r O I),Disjoint_sym,D).
 pose proof (pair_cover _ _ _ _ V W (in_eq _ _));pose proof (K a);pose proof (K b);lia.
Qed.

Theorem cross_six G H : Regular 2 G -> Regular 2 H -> meet_across G H ->
 length G+length H<=6.
Proof.
 intros U V J. assert (W:meet_across H G) by
   (intros a b A B D;apply (J b a B A),Disjoint_sym,D).
 assert (K:forall A B,Regular 2 A -> Regular 2 B -> meet_across A B ->
                   length A<=6 /\ (0<length B -> length A<=4)).
 { intros A B R S T. split;[apply g_two_at_most_six;apply R|].
   destruct B as [|b B];[simpl;lia|]. intro H1.
   pose proof (proj1 (member_size _ _ S _ (in_eq _ _))) as M.
   destruct b as [|u [|v [|w L]]];try discriminate.
   pose proof (pair_cover _ _ _ _ R T (in_eq _ _)).
   pose proof (pair_graph_cap A u R);pose proof (pair_graph_cap A v R);lia. }
 pose proof (K G H U V J);pose proof (K H G V U W).
 pose proof (cross_four _ _ U V J);pose proof (cross_four _ _ V U W);lia.
Qed.

Definition tails22 F S a b:=link [a;b] (bucket80 F S a b).
Lemma tails_count F S a b : length (tails22 F S a b)=mult80 F S a b.
Proof.
 unfold tails22,mult80. rewrite length_link. unfold Spread.deg.
 assert (K:forall r, In r (bucket80 F S a b) -> containsb [a;b] r=true).
 { intros r R;apply in_bucket in R as (_&A&B);apply in_inter_iff in A,B.
   apply containsb_true_iff. intros x [<-|[<-|[]]];tauto. }
 revert K. generalize (bucket80 F S a b). induction l as [|r L IH];auto.
 intro K. cbn [filter]. rewrite (K _ (in_eq _ _));cbn [length].
 rewrite IH;auto. intros t T;apply K;right;auto.
Qed.
Lemma tails_regular F S a b : Regular 4 F -> a<>b -> Regular 2 (tails22 F S a b).
Proof.
 intros U N. apply (reg_link 4 (bucket80 F S a b) [a;b]);[apply reg_filter,U|repeat constructor;simpl;intuition].
Qed.
Lemma tails_cross F S a b c d : Intersecting F -> side_two F S -> NoDup [a;b;c;d] ->
 meet_across (tails22 F S a b) (tails22 F S c d).
Proof.
 intros J W N r s R T. apply in_link_inv in R as (u&U&_&->);apply in_link_inv in T as (v&V&_&->).
 apply in_bucket in U as (U&A&B);apply in_bucket in V as (V&C&D).
 assert (K:Disjoint [a;b] [c;d] /\ a<>b /\ c<>d).
 { repeat match goal with | M:NoDup (_::_) |- _ => inversion M;subst;clear M end.
   unfold Disjoint;simpl in *;intuition congruence. }
 destruct K as (K&AB&CD). destruct (meet_witness _ _ (J u v U V)) as (x&X&Y).
 assert (Z:~In x S).
 { intro I. apply (K x);simpl.
   - destruct (pair_either _ _ _ (W _ U) A B AB x (proj2 (in_inter_iff _ _ _) (conj X I)));auto.
   - destruct (pair_either _ _ _ (W _ V) C D CD x (proj2 (in_inter_iff _ _ _) (conj Y I)));auto. }
 apply in_inter_iff in A,B,C,D.
 intro E;apply (E x);apply in_setminus_iff;split;auto;simpl;intuition congruence.
Qed.
Theorem complementary_six F S a b c d : Regular 4 F -> Intersecting F -> side_two F S ->
 NoDup [a;b;c;d] -> mult80 F S a b+mult80 F S c d<=6.
Proof.
 intros U J W N. assert (K:a<>b /\ c<>d).
 { repeat match goal with | M:NoDup (_::_) |- _ => inversion M;subst;clear M end.
   simpl in *;intuition. }
 rewrite <-!tails_count. apply cross_six;[apply tails_regular|apply tails_regular|apply tails_cross];tauto.
Qed.
