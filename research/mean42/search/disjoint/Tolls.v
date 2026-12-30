Require Export Offers SplitLinks.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.
Definition names G K (g h:nat->nat) :=
 (forall x, h (g x)=x) /\ (forall x,g (h x)=x) /\
 SubFamilySetEq G (rmapF g (fam K)) /\ SubFamilySetEq (rmapF g (fam K)) G.
Definition cut K h R:=LinkLP.tr (points (fam K)) (rmap h R).
Lemma named_cut G K g h R : names G K g h -> meets G R ->
 NoDup (rmap g (cut K h R)) /\
 incl (rmap g (cut K h R)) R /\ incl (rmap g (cut K h R)) (points G) /\
 meets (fam K) (cut K h R).
Proof.
 intros (I&J&A&B) M. split;[apply (rmap_NoDup _ _ I),tr_NoDup,points_NoDup|].
 split.
 - intros x X;apply in_rmap_iff in X as (z&Z&->);apply in_tr in Z as [_ Z].
   apply in_rmap_iff in Z as (y&Y&->);rewrite J;auto.
 - split.
   + intros x X;apply in_rmap_iff in X as (z&Z&->);apply in_tr in Z as [Z _].
     apply in_points in Z as (T&T1&T2).
     destruct (B _ (in_map (rmap g) _ _ T1)) as (D&W&E). apply in_points;exists D.
     split;auto. apply (proj1 E),in_map,T2.
   + intros T W D. destruct (B _ (in_map (rmap g) _ _ W)) as (C&U&E).
     apply (M _ U). intros x X Y;apply (proj2 E) in X. apply in_rmap_iff in X as (y&V&->).
     apply (D _ V),in_tr;split;[apply in_points;exists T;auto|].
     apply in_rmap_iff;exists (g y);split;auto.
Qed.
Lemma cut_limit G K g h R p : names G K g h -> meets G R ->
 qualified (fam K) p (rate K)=true -> Disjoint (rmap g p) R ->
 rate K<=length (cut K h R) /\
 (length (cut K h R)<=rate K -> In (cut K h R) (covers_in (fam K) p (rate K))).
Proof.
 intros P M Q E. destruct (named_cut _ _ _ _ _ P M) as (_&A&_&B).
 assert (H:length (cut K h R)<=rate K -> In (cut K h R) (covers_in (fam K) p (rate K))).
 { intro L. apply filter_In;split;[apply filter_in_subs_le,L|].
   apply andb_true_iff;split.
   - apply disjf_correct. intros x X Y;apply (E (g x));[apply in_map|apply A,in_map];auto.
   - apply forallb_forall;intros y Y;apply negb_true_iff,Bool.not_true_iff_false;rewrite disjf_correct;auto. }
 split;auto. destruct (le_lt_dec (length (cut K h R)) (rate K));[|lia].
 unfold qualified in Q. rewrite forallb_forall in Q. apply Nat.leb_le,Q,H;auto.
Qed.
Lemma star_order p F L : Permutation F L -> Permutation (starF p F) (starF p L).
Proof.
 unfold starF;intro E;induction E;cbn [filter];[constructor| | |eapply Permutation_trans;eauto].
 - destruct (memb p x);auto.
 - destruct (memb p x),(memb p y);auto using perm_swap.
Qed.
Lemma star_equal p G H : SetNoDup G -> SetNoDup H ->
 SubFamilySetEq G H -> SubFamilySetEq H G -> length (starF p G)=length (starF p H).
Proof.
 intros M N E D;apply length_SetEq_families;try apply SetNoDup_filter;auto.
 - intros a A;apply filter_In in A as [A P];apply memb_true_iff in P.
   destruct (E _ A) as (b&B&W);exists b;split;auto. apply filter_In;split;auto. apply memb_true_iff,(proj1 W),P.
 - intros a A;apply filter_In in A as [A P];apply memb_true_iff in P.
   destruct (D _ A) as (b&B&W);exists b;split;auto. apply filter_In;split;auto. apply memb_true_iff,(proj1 W),P.
Qed.
Lemma named_star G K g h p : SetNoDup G -> In K catalogue -> names G K g h ->
 length (starF (g p) G)=length (starF p (fam K)).
Proof.
 intros U I (X&Z&E&D).
 assert (M:SetNoDup (fam K)).
 { assert (C:forallb (fun K=>setnodupb (fam K)) catalogue=true) by (exact (eq_refl true <: forallb (fun K=>setnodupb (fam K)) catalogue=true)).
   rewrite forallb_forall in C. apply setnodupb_correct,C,I. }
 rewrite (star_equal (g p) G (rmapF g (fam K)) U (ltac:(apply SetNoDup_map;[exact M|intros;apply (proj1 (rmap_SetEq_iff g h X _ _));assumption])) E D).
 assert (Q:forall a,memb (g p) (rmap g a)=memb p a).
 { intro a;apply boolProp;rewrite !memb_true_iff,in_rmap_iff. split.
   - intros (y&Y&A);apply (relabel_inj g h X) in A;subst;auto.
   - intro Y;exists p;auto. }
 unfold starF,rmapF. clear E D M. generalize (fam K). intro L;induction L;cbn [map filter];auto.
 rewrite Q;destruct (memb p a);simpl;auto.
Qed.
Definition outside x F := filter (fun R=>negb (memb x R)) F.
Lemma debit F x d G K g h y : SetNoDup G -> incl G (Lx x F) ->
 In K catalogue -> names G K g h -> (forall z,length (starF z F)<=d) ->
 length (starF (g y) (outside x F))<=d-length (starF y (fam K)).
Proof.
 intros M N I H C. rewrite <- (named_star G K g h y M I H).
 assert (B:length (starF (g y) G)<=length (starF (g y) (Lx x F))).
 { apply NoDup_incl_length;[apply NoDup_filter,SetNoDup_NoDup,M|].
   intros v V;apply filter_In in V;apply filter_In;intuition. }
 rewrite Lx_eq,through_map in B. specialize (C (g y)).
 pose proof (Permutation_length (star_order (g y) _ _ (part_perm (memb x) F))) as Q.
 unfold outside,starF in *. rewrite filter_app,app_length in Q.
 destruct (Nat.eqb x (g y));lia.
Qed.
Lemma toll F x d G K g h p H : SetNoDup G -> incl G (Lx x F) ->
 In K catalogue -> names G K g h -> (forall z,length (starF z F)<=d) ->
 NoDup H -> incl H (outside x F) ->
 length H<=tax (fam K) d p+length (miss (rmap g p) H).
Proof.
 intros M N I E C W J. unfold tax. induction p as [|y p IH];cbn [rmap map fold_right].
 - assert (V:miss [] H=H).
   { clear W J;unfold miss,DisjointFrom;induction H as [|a H IH];auto;cbn [filter];change (a::filter (disjointb []) H=a::H);f_equal;exact IH. }
   rewrite V;lia.
 - assert (B:length (starF (g y) (miss (rmap g p) H))<=d-length (starF y (fam K))).
   { eapply Nat.le_trans;[|exact (debit _ _ _ _ _ _ _ y M N I E C)].
     apply NoDup_incl_length;[apply NoDup_filter,NoDup_filter;auto|].
     intros v V;apply filter_In in V as [V A];apply in_DisjointFrom in V as [V _].
     apply filter_In;auto. }
   pose proof (filter_length (memb (g y)) (miss (rmap g p) H)) as Q.
   assert (T:filter (fun a=>negb (memb (g y) a)) (miss (rmap g p) H)=miss (g y::rmap g p) H).
   { unfold miss,DisjointFrom. rewrite filter_filter_comm. apply filter_ext;intro a.
     apply boolProp. rewrite andb_true_iff,negb_true_iff,memb_false_iff,!disjointb_correct.
     split;[intros [M1 D] z [<-|V] P;[auto|apply (D _ V P)]|intros D;split;[exact (D _ (in_eq _ _))|intros z V;exact (D _ (or_intror V))]]. }
   rewrite T in Q. unfold starF in B.
   unfold starF,rmap in *;lia.
Qed.
