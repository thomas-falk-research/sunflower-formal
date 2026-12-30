(** Necessary conditions for the other branch, without a census of four-sets. *)
Require Export Seventh Dense.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Definition meets L R := forall A, In A L -> ~Disjoint A R.
Definition need n := if 9<=?n then 3 else if 7<=?n then 2 else 0.
Definition check_need K :=
 let G:=fam K in
 forallb (fun t=> (need (length K)<=?length t) || existsb (fun a=>disjf a t) G)
         (subs_le 2 (points G)).
Lemma catalogue_covers : forallb check_need catalogue=true.
Proof. vm_compute. reflexivity. Qed.

Lemma transversal_min G R : PB 3 G -> meets G R -> need (length G)<=length R.
Proof.
 intros U J. destruct (census_complete G U) as (K&I&(g&h&X&Z&M&Q)&Len).
 pose proof (proj2 (inverse_cover _ _ _ _ X Z M Q)) as P.
 set (T:=LinkLP.tr (points (fam K)) (rmap h R)).
 assert (S:length T<=length R).
 { assert (L:length (rmap h R)=length R) by apply map_length.
   rewrite <-L;apply NoDup_incl_length;[apply tr_NoDup,points_NoDup|intros x A;apply in_tr in A;tauto]. }
 rewrite <-Len. destruct (le_lt_dec (length T) 2) as [A|A].
 - pose proof catalogue_covers as E;rewrite forallb_forall in E.
   specialize (E K I);unfold check_need in E;rewrite forallb_forall in E.
   specialize (E T (filter_in_subs_le _ _ _ A)).
   apply orb_true_iff in E as [H|H];[apply Nat.leb_le in H;lia|].
   apply existsb_exists in H as (B&B1&B2);apply disjf_correct in B2.
   destruct (P _ B1) as (C&V&Y). apply in_map_iff in V as (D&<-&W).
   exfalso;apply (J D W),(proj1 (rel_dis h g Z _ _)).
   intros x DX RX. apply (proj2 Y) in DX. apply (B2 _ DX),in_tr;split;auto.
   apply in_points;exists B;auto.
 - unfold need;repeat destruct (_<=?_);lia.
Qed.
Lemma transversal_part G R : PB 3 G -> meets G R ->
 need (length G)<=length (inter R (points G)).
Proof.
 intros U V. apply transversal_min;auto. intros A I D. apply (V A I).
 intros x X Y. apply (D _ X),in_inter_iff;split;auto. apply in_points;exists A;auto.
Qed.
Lemma separated_min L Y R : Regular 3 L -> In Y L -> 9<=num Y L -> meets L R ->
 need (num Y L)+need (length (touch Y L))<=length R.
Proof.
 intros U V H M. set (A:=miss Y L). set (B:=touch Y L).
 assert (I:PB 3 A) by (apply (apart_PB 2 _ _ U V)).
 assert (J:PB 3 B).
 { assert (W:Regular 3 B) by (apply reg_filter,U). destruct W as (W&D&T).
   split;auto. split;auto. split;auto. apply cross_inter;auto;lia. }
 assert (E:Disjoint (points A) (points B)).
 { intros x X Z;apply in_points in X as (a&Q&T);apply in_points in Z as (b&S&O).
   apply (separated _ _ U V H a b Q S x T O). }
 assert (MA:meets A R) by (intros a K;apply M;apply in_DisjointFrom in K;tauto).
 assert (MB:meets B R) by (intros a K;apply M;apply in_Meeting in K;tauto).
 pose proof (transversal_part _ _ I MA). pose proof (transversal_part _ _ J MB).
 assert (Q:(tally (fun x=>pt x (points A)+pt x (points B)) R<=mass R*1)%Z)
   by (apply sum_below;intros;apply pt_edge,E).
 rewrite linear_add,!count_pt in Q. unfold mass in Q. change (need (length A)+need (length B)<=length R). lia.
Qed.
Lemma external_row F x : Regular 4 F -> Intersecting F -> 21<=length F -> In x (points F) ->
 exists R, In R F /\ ~In x R /\ meets (Lx x F) R.
Proof.
 intros U J L I. pose proof (all_degrees _ U x I) as D.
 pose proof (filter_length (memb x) F) as H. unfold deg,mass,starF in D.
 destruct (filter (fun a=>negb (memb x a)) F) as [|R K] eqn:E;[simpl in H;lia|].
 assert (A:In R (filter (fun a=>negb (memb x a)) F)) by (rewrite E;left;auto).
 apply filter_In in A as (V&N);apply negb_true_iff,memb_false_iff in N.
 exists R;split;auto;split;auto. intros T Q O.
 rewrite Lx_eq in Q;apply in_map_iff in Q as (B&<-&P);apply filter_In in P as (P&_).
 apply (J _ _ P V). intros y W Z. apply (O y);auto. apply in_strip;split;congruence.
Qed.
Theorem star_dichotomy F x : Regular 4 F -> Intersecting F -> 21<=length F -> In x (points F) ->
 length (starF x F)<=16 \/ (mx F x<=6 /\ length (starF x F)<=18).
Proof.
 intros U J L I. destruct (le_lt_dec (length (starF x F)) 16);auto.
 destruct (external_row _ _ U J L I) as (R&V&_&C).
 pose proof (Lx_reg x F U) as T. pose proof (member_size _ _ U _ V) as [S _].
 assert (E:length (Lx x F)=length (starF x F)) by (rewrite Lx_eq,map_length;auto).
 destruct (choose_win (Lx x F) ltac:(intro N;rewrite N in E;simpl in E;lia)) as (Y&W).
 pose proof (peak_eq _ _ W) as G;fold (mx F x) in G.
 assert (M:mx F x<=6).
 { destruct (le_lt_dec 9 (num Y (Lx x F))) as [P|P].
   - pose proof (separated_min _ _ _ T (proj1 W) P C) as Q.
     pose proof (at_most _ _ T (proj1 W)). pose proof (dec_sum Y (Lx x F)).
     unfold need in Q. rewrite (proj2 (Nat.leb_le _ _) P) in Q.
     assert (Z:7<=length (touch Y (Lx x F))) by lia. rewrite (proj2 (Nat.leb_le _ _) Z) in Q.
     destruct (9<=?length (touch Y (Lx x F)));lia.
   - destruct (le_lt_dec 7 (num Y (Lx x F)));[pose proof (Links.cap16 _ _ T W ltac:(lia))|];lia. }
 right;split;auto. destruct (le_lt_dec 19 (length (starF x F))) as [H|H];[|lia].
 apply in_points in I as (A&B&X). pose proof (proj1 (peak19 _ _ _ U B X H)) as K.
 pose proof (proj1 (local_link _ _ _ U B X)). unfold marked in K;apply orb_true_iff in K as [K|K];apply Nat.leb_le in K;lia.
Qed.

Local Open Scope Z_scope.
Lemma stable_total F : Intersecting F -> total_meetings F=mass F*mass F.
Proof.
 intro J;apply tally_const. intros R I. unfold mass;f_equal.
 pose proof (meeting_disjoint_partition R F).
 assert (E:DisjointFrom R F=[]).
 { destruct (DisjointFrom R F) as [|B L] eqn:E;auto.
   assert (A:In B (DisjointFrom R F)) by (rewrite E;left;auto).
   apply in_DisjointFrom in A as [A D];exfalso;apply (J _ _ I A D). }
 rewrite E in H;exact H.
Qed.
Lemma large_point F b : Regular 4 F -> Intersecting F ->
 52*b*mass F < 18*mass F*mass F+2*mass F ->
 exists x,In x (points F) /\ b<deg F x.
Proof.
 intros U J H. destruct (split_list (points F) (fun x=>b<deg F x)) as [P|P].
 - intros;lia.
 - exact P.
 - exfalso. assert (T:tally (value F) (points F)<=tally (fun x=>13*b*deg F x) (points F)).
   { apply sum_lte. intros x X;specialize (P _ X);pose proof (value_sq _ x U).
     assert (0<=deg F x) by (unfold deg,mass;lia). nia. }
   rewrite linear_mul,(incidence_budget _ _ U) in T.
   pose proof (total_value _ U) as M. rewrite stable_total in M by auto. nia.
Qed.
Theorem intersecting30 F : Regular 4 F -> Intersecting F -> length F=30%nat ->
 capped F 18 /\ exists x,In x (points F) /\ 11<=deg F x /\
 (17<=deg F x -> (mx F x<=6)%nat).
Proof.
 intros U J L. assert (B:(21<=length F)%nat) by lia.
 split.
 - intros x X;pose proof (star_dichotomy F x U J B X);unfold deg,mass;lia.
 - destruct (large_point F 10 U J (ltac:(unfold mass;rewrite L;lia))) as (x&X&D).
   exists x;pose proof (star_dichotomy F x U J B X). unfold deg,mass in *;intuition lia.
Qed.
