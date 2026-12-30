(** On any fixed internal support, count exterior intersections forced
    by shared collisions with a fully internal row. *)
Require Export Pentagon Rebate.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Definition cutrow V := LinkLP.tr V.
Definition conflict a b s :=
 negb (seteqf a b) && negb (seteqf a s) && negb (seteqf b s) &&
 seteqf (inter a s) (inter a b) && seteqf (inter b s) (inter a b).
Definition selected S a x b := memb x b && existsb (conflict a b) S.
Lemma forced F V A B C s : Regular 4 F -> In A F -> In B F -> In C F ->
 SetEq s C -> incl s V -> conflict (cutrow V A) (cutrow V B) s=true ->
 ~ Disjoint (setminus A V) B.
Proof.
 intros U I J K W L P D. unfold conflict in P. rewrite !andb_true_iff in P.
 destruct P as ((((P1&P2)&P3)&P4)&P5).
 apply negb_true_iff,Bool.not_true_iff_false in P1,P2,P3.
 rewrite seteqf_correct in P1,P2,P3,P4,P5.
 apply (Link23.three_sunflower _ (proj2 (proj2 U)) A B C
     (inter (cutrow V A) (cutrow V B)) I J K).
 - intros [M N];apply P1;split;intros z Z;apply in_tr in Z;apply in_tr;intuition.
 - intros [M N];apply P2;destruct W as [W W'];split;intros z Z.
   + apply in_tr in Z;apply W',M;tauto.
   + apply in_tr;split;auto.
 - intros [M N];apply P3;destruct W as [W W'];split;intros z Z.
   + apply in_tr in Z;apply W',M;tauto.
   + apply in_tr;split;auto.
 - split;intros z Z;apply in_inter_iff in Z as [X Y];apply in_inter_iff.
   + assert (H:In z V).
     { destruct (in_dec Nat.eq_dec z V);auto. exfalso;apply (D z);[apply in_setminus_iff|];auto. }
     split;apply in_tr;auto.
   + apply in_tr in X,Y;tauto.
 - eapply SetEq_trans;[|exact P4]. destruct W as [W W'];split;intros z Z;
     apply in_inter_iff in Z as [X Y];apply in_inter_iff.
   + split;[apply in_tr|];auto.
   + apply in_tr in X;intuition.
 - eapply SetEq_trans;[|exact P5]. destruct W as [W W'];split;intros z Z;
     apply in_inter_iff in Z as [X Y];apply in_inter_iff.
   + split;[apply in_tr|];auto.
   + apply in_tr in X;intuition.
Qed.
Lemma pair_six L y : Regular 3 L -> length (starF y L)<=6.
Proof.
 intro U. destruct (reg_link _ _ [y] U ltac:(repeat constructor;auto)) as [G [D M]].
 rewrite <- (map_length (strip y)),<-Lx_eq.
 destruct (le_dec (length (Lx y L)) 6);auto.
 exfalso; apply M,f_2_3_upper;auto. change (7<=length (Lx y L)). lia.
Qed.
Lemma both_points L x y : Regular 4 L -> x<>y -> (forall A,In A L -> In x A /\ In y A) ->
 length L<=6.
Proof.
 intros U N H. pose proof (pair_six _ y (Lx_reg x _ U)) as B.
 rewrite Lx_eq,through_map,(proj2 (Nat.eqb_neq x y) N) in B.
 eapply Nat.le_trans;[apply NoDup_incl_length;[apply simple,U|]|exact B].
 intros a A;apply filter_In;split;[apply filter_In;split;auto|];apply memb_true_iff;apply H,A.
Qed.
Lemma exterior_sum V L x E : Regular 4 L -> In x V -> Disjoint E V ->
 (forall A,In A L -> In x A /\ ~Disjoint E A) -> length L<=6*length E.
Proof.
 revert L;induction E as [|y E IH];intros L U X K H.
 - destruct L;[auto|]. exfalso;apply (proj2 (H _ (in_eq _ _)));intros z [].
 - pose proof (filter_length (memb y) L) as B.
   assert (A:length (filter (memb y) L)<=6).
   { apply (both_points _ x y);[apply reg_filter,U|intro W;subst;apply (K _ (in_eq _ _) X)|].
     intros a I;apply filter_In in I as [I M];split;[apply H,I|apply memb_true_iff,M]. }
   specialize (IH _ (reg_filter _ _ (fun a=>negb (memb y a)) U) X (ltac:(intros z Z;apply K;right;auto))).
   assert (T:length (filter (fun a=>negb (memb y a)) L)<=6*length E).
   { apply IH. intros a I;apply filter_In in I as [I M]. apply negb_true_iff,memb_false_iff in M.
     specialize (H _ I);split;[tauto|]. intro O;apply (proj2 H);intros z [<-|Z];[auto|exact (O _ Z)]. }
   cbn [length];lia.
Qed.
Lemma cut_length F A V : Regular 4 F -> In A F -> NoDup V ->
 length (setminus A V)=4-length (cutrow V A).
Proof.
 intros U I N. destruct (member_size _ _ U A I) as [S T].
 assert (E:Permutation (filter (fun x=>memb x V) A) (cutrow V A)).
 { apply NoDup_Permutation;[apply NoDup_filter;auto|apply tr_NoDup,N|].
   intro z;unfold cutrow. rewrite filter_In,memb_true_iff,in_tr;tauto. }
 pose proof (Permutation_length E). pose proof (filter_length (fun x=>memb x V) A).
 unfold setminus;lia.
Qed.
Lemma project_count (f:row->bool) V F :
 length (filter f (map (cutrow V) F))=length (filter (fun R=>f (cutrow V R)) F).
Proof. induction F;cbn [map filter];auto. destruct (f (cutrow V a));cbn [length];auto. Qed.
Lemma filter_congr (f:row->bool) G H : Permutation G H ->
 length (filter f G)=length (filter f H).
Proof.
 intro P;induction P;cbn [filter];auto.
 - destruct (f x);cbn [length];auto.
 - destruct (f x),(f y);reflexivity.
 - congruence.
Qed.
Theorem exterior_load F S T V a x : Regular 4 F -> SubFamilySetEq S F ->
 NoDup V -> (forall s, In s S -> incl s V) -> In x V ->
 Permutation T (map (cutrow V) F) -> In a T ->
 length (filter (selected S a x) T)<=6*(4-length a).
Proof.
 intros U J N L X P I. rewrite (filter_congr _ _ _ P),project_count.
 apply (Permutation_in _ P) in I. apply in_map_iff in I as (A&<-&I).
 rewrite <- (cut_length F _ _ U I N).
 apply (exterior_sum V _ x);[apply reg_filter,U|auto|apply setminus_disjoint|].
 intros B B1. apply filter_In in B1 as [B1 H].
 unfold selected in H. apply andb_true_iff in H as [M H]. apply memb_true_iff in M.
 apply in_tr in M. split;[tauto|]. apply existsb_exists in H as (s&D&G).
 destruct (J _ D) as (C&C1&E). exact (forced _ _ _ _ _ _ U I B1 C1 E (L _ D) G).
Qed.
Record sample := {support:nat; planted:Family; projected:Family; pivot:nat; target:nat}.
Definition test z :=
 let V:=seq 0 (support z) in
 let T:=projected z in let S:=planted z in
 let a:=nth (pivot z) T [] in
 (length S=?5) && (length T=?69) && (pivot z <? length T) && (target z <? support z)
 && forallb (forallb (fun y=>y <? support z)) S
 && (6*(4-length a) <? length (filter (selected S a (target z)) T)).
Definition realizes F z :=
 Regular 4 F /\ SubFamilySetEq (planted z) F /\
 Permutation (projected z) (map (cutrow (seq 0 (support z))) F).
Lemma test_sound z : test z=true -> forall F,~realizes F z.
Proof.
 unfold test;rewrite !andb_true_iff. intros (((((_&_)&I)&X)&G)&H) F (U&M&P).
 apply Nat.ltb_lt in I,X,H. rewrite forallb_forall in G.
 assert (L:forall s,In s (planted z) -> incl s (seq 0 (support z))).
 { intros s S y Y. specialize (G s S);rewrite forallb_forall in G.
   specialize (G _ Y);apply Nat.ltb_lt in G;apply in_seq;lia. }
 assert (Z:In (target z) (seq 0 (support z))) by (apply in_seq;lia).
 pose proof (exterior_load _ _ _ _ _ _ U M (seq_NoDup _ _) L Z P (nth_In _ [] I));lia.
Qed.
