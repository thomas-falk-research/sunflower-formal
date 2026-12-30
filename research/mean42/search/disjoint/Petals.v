Require Export Design.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Lemma support_in F R x A : present (singletons F R x) A -> incl A (supp F R x).
Proof.
 intros (B&J&E) z Z;apply in_points;exists B;split;[assumption|apply (proj1 E),Z].
Qed.
Lemma restore F R x A : present (singletons F R x) A ->
 Disjoint R A /\ exists U, In U F /\ (forall z,In z U <-> z=x \/ In z A).
Proof.
 intros (B&J&E). apply in_DisjointFrom in J as [J D]. rewrite Lx_eq in J.
 apply in_map_iff in J as (U&<-&W). apply filter_In in W as [W P]. apply memb_true_iff in P.
 rewrite equiv in E. split.
 - intros z I Z. apply E in Z. apply (D z);[apply in_strip;split;[auto|apply in_strip in Z;tauto]|auto].
 - exists U;split;auto. intro z. rewrite E,in_strip. destruct (Nat.eq_dec z x);subst;tauto.
Qed.
Lemma off_inter R A B U V : Disjoint R A -> Disjoint R B ->
 (forall z,~In z R -> (In z U <-> In z A)) ->
 (forall z,~In z R -> (In z V <-> In z B)) ->
 (forall z,In z R -> In z U -> In z V -> False) ->
 SetEq (inter U V) (inter A B).
Proof.
 intros D E H G W. apply equiv;intro z;rewrite !in_inter_iff.
 destruct (in_dec Nat.eq_dec z R) as [M|M].
 - specialize (W z M);specialize (D z M);tauto.
 - rewrite H,G;tauto.
Qed.
Lemma collision F R a b A B E D C : Regular 4 F -> In a R -> In b R -> a<>b ->
 present (singletons F R a) A -> present (singletons F R b) B ->
 In E F -> ~In a E -> ~In b E -> Disjoint R D ->
 (forall z,~In z R -> (In z E <-> In z D)) ->
 SetEq (inter A B) C -> SetEq (inter A D) C -> SetEq (inter B D) C -> False.
Proof.
 intros H I J N AA BB W T L P Q X Y Z.
 destruct (restore _ _ _ _ AA) as (DA&U&M&R1).
 destruct (restore _ _ _ _ BB) as (DB&V&O&R2).
 assert (UA:forall z,~In z R -> (In z U <-> In z A)).
 { intros z K;rewrite R1;intuition congruence. }
 assert (VB:forall z,~In z R -> (In z V <-> In z B)).
 { intros z K;rewrite R2;intuition congruence. }
 apply (Link23.three_sunflower _ (proj2 (proj2 H)) U V E C M O W).
 - intros [S _]. specialize (S a);rewrite R1,R2 in S. specialize (DB a I);tauto.
 - intros [S _];apply T,S,R1;auto.
 - intros [S _];apply L,S,R2;auto.
 - eapply SetEq_trans;[|exact X]. apply (off_inter _ _ _ _ _ DA DB UA VB).
   intros z K;rewrite R1,R2;specialize (DA z K);specialize (DB z K);intuition congruence.
 - eapply SetEq_trans;[|exact Y]. apply (off_inter _ _ _ _ _ DA P UA Q).
   intros z K;rewrite R1;specialize (DA z K);intuition congruence.
 - eapply SetEq_trans;[|exact Z]. apply (off_inter _ _ _ _ _ DB P VB Q).
   intros z K;rewrite R2;specialize (DB z K);intuition congruence.
Qed.
Lemma split_len (A B:row) : length (inter A B)+length (setminus A B)=length A.
Proof.
 induction A;auto. unfold inter,setminus in *;simpl.
 destruct (in_dec_nat a B);destruct (memb a B) eqn:E;simpl;try lia;
 [apply memb_true_iff in i;congruence|apply memb_true_iff in E;tauto].
Qed.

Definition edge_tail F R a b D:=exists E, In E (cell F R [a;b]) /\ setminus E R=D.
Lemma tail_size F R a b D : Regular 4 F -> a<>b -> edge_tail F R a b D ->
 NoDup D /\ length D=2.
Proof.
 intros H N (E&W&<-). apply cell_in in W as [W L].
 destruct (member_size _ _ H _ W) as [G M].
 split;[apply setminus_NoDup;auto|]. pose proof (split_len E R).
 assert (length (inter E R)=length [a;b]).
 { apply same_len;[apply inter_NoDup,M|repeat constructor;simpl;intuition|].
   rewrite equiv in L;intro z;rewrite <-L,!in_inter_iff;tauto. }
 cbn in H1;lia.
Qed.
Lemma avoids_third F R x y D : large F R x -> In y R -> x<>y -> edge_tail F R x y D ->
 Disjoint D (supp F R x).
Proof.
 intros (U&I&J&N) L T (E&W&<-). apply cell_in in W as [W [_ G]].
 assert (M:In (strip x E) (touch (strip x R) (Lx x F))).
 { apply in_Meeting;split.
   - apply link_in;auto. specialize (G x (or_introl eq_refl));apply in_inter_iff in G;tauto.
   - intro D1. apply (D1 y);apply in_strip;split;auto.
     specialize (G y (or_intror (or_introl eq_refl)));apply in_inter_iff in G;tauto. }
 intros z Z V;apply in_points in V as (A&P&Q). apply in_setminus_iff in Z.
 apply (separated _ _ (Lx_reg _ _ U) (link_in _ _ _ I J) N A _ P M z Q).
 apply in_strip;intuition congruence.
Qed.
