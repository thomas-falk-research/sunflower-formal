(** Use the losses at both ends of one diagonal. *)
Require Export Wheel78.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.

Definition limited78 k P B := forall b, In b B -> mass (Meeting b P)<=k.

Lemma witnesses78 k P B L : limited78 k P B -> incl L (points B) ->
 exists W, incl L (points W) /\ lack W P<=Z.of_nat (length L)*k.
Proof.
 intros H. induction L as [|x L IH];intro I.
 - exists [];split;[apply incl_nil|reflexivity].
 - destruct (IH (fun t V=>I t (or_intror V))) as (W&J&M).
   specialize (I _ (in_eq _ _)). apply in_points in I as (b&V&X).
   exists (b::W);split.
   + intros y [<-|Y];apply in_points.
     * exists b;split;auto;left;auto.
     * apply J,in_points in Y as (v&A&C). exists v;split;auto;right;auto.
   + change (mass (Meeting b P)+lack W P<=Z.of_nat (S (length L))*k).
     rewrite Nat2Z.inj_succ;specialize (H _ V);nia.
Qed.

Lemma left_over78 P W x : In x (points (isolated P W)) ->
 In x (points P) /\ ~In x (points W).
Proof.
 intro I;apply in_points in I as (p&I&X);apply iso_spec in I as [U V].
 split;[apply in_points;exists p;auto|].
 intro T;apply in_points in T as (w&H&J);apply (V _ H x);auto.
Qed.

Lemma covers78 A P r W : joined80 A P -> In r A ->
 incl (inter r (points P)) (points W) -> mass P<=lack W P.
Proof.
 intros [_ J] R H.
 pose proof (clean_count P W) as U;rewrite lack_flip in U.
 assert (E:isolated P W=[]).
 { destruct (isolated P W) as [|p L] eqn:K;auto;exfalso.
   assert (I:In p (isolated P W)) by (rewrite K;left;auto).
   apply iso_spec in I as [I Q].
   destruct (meet_witness _ _ (J r p (in_or_app _ _ _ (or_introl R))
     (in_or_app _ _ _ (or_intror I)))) as (x&X&Y).
   assert (Z:In x (points (isolated P W))) by
     (apply in_points;exists p;split;auto;rewrite K;left;auto).
   apply left_over78 in Z as [Z V]. apply V,H,in_inter_iff;auto. }
 rewrite E in U. change (mass P<=0+lack W P) in U;lia.
Qed.

Lemma three_into78 k P A B r T :
 joined80 A P -> In r A -> limited78 k P B -> 11+2*k<=mass P ->
 NoDup T -> length T=3%nat -> incl T r -> incl T (points B) -> incl T (points P).
Proof.
 intros J R H L N E I G x X.
 destruct (in_dec Nat.eq_dec x (points P)) as [Y|Y];auto;exfalso.
 apply in_split in X as (U&V&X);subst T.
 destruct (witnesses78 _ _ _ (U++V) H
   ltac:(intros t A1;apply G;rewrite in_app_iff in *;cbn [In];tauto)) as (W&D&M).
 rewrite app_length in E,M;cbn [length] in E.
 replace (length U+length V)%nat with 2%nat in M by lia.
 change (lack W P<=2*k) in M.
 pose proof (clean_count P W) as S;rewrite lack_flip in S.
 assert (K:part80 (isolated P W) P) by (apply subfilter79,(left80 _ _ (rev80 _ _ J))).
 pose proof (touch_twice _ _ _ (keep80 _ _ _ _ J (self79 _ (left80 _ _ J)) K) R
   ltac:(unfold mass,row in *;lia)) as C.
 destruct (member_size _ _ (left80 _ _ J) _ R) as [F Q].
 assert (ND:NoDup ((U++x::V)++inter r (points (isolated P W)))).
 { apply cat_nodup;auto using inter_NoDup. intros t T B1.
   apply in_inter_iff in B1 as [_ B1];apply left_over78 in B1 as [P1 P2].
   rewrite in_app_iff in T;destruct T as [Z|[<-|Z]];[|contradiction|];
    apply P2,D,in_app_iff;tauto. }
 pose proof (NoDup_incl_length ND (incl_app I (inter_Subset_l _ _))).
 rewrite !app_length in *;cbn [length] in *;lia.
Qed.

Theorem two_way_upper k l P A B r :
 joined80 A P -> joined80 A B -> In r A ->
 limited78 k P B -> limited78 l B P ->
 11+2*k<=mass P -> 4*k<mass P -> 3*l<mass B ->
 (length (inter r (points B))<=2)%nat.
Proof.
 intros J K R H G M L D.
 destruct (member_size _ _ (left80 _ _ J) _ R) as [F N].
 set (T:=inter r (points B)).
 assert (I:incl T r) by apply inter_Subset_l.
 assert (V:incl T (points B)) by (intros t U;apply in_inter_iff in U;tauto).
 assert (Q:NoDup T) by (apply inter_NoDup,N).
 destruct (le_dec 4 (length T)) as [C|C].
 - exfalso. assert (Y:incl r T) by (apply NoDup_length_incl;auto;lia).
   destruct (witnesses78 _ _ _ r H (incl_tran Y V)) as (W&E&B1).
   pose proof (covers78 _ _ _ _ J R (incl_tran (inter_Subset_l _ _) E)).
   rewrite F in B1;change (lack W P<=4*k) in B1;lia.
 - destruct (le_dec (length T) 2);auto;exfalso.
   assert (Y:length T=3%nat) by lia.
   destruct (witnesses78 _ _ _ T G (three_into78 _ _ _ _ _ T J R H M Q Y I V)) as (W&E&B1).
   pose proof (covers78 _ _ _ _ K R E).
   rewrite Y in B1;change (lack W B<=3*l) in B1;lia.
Qed.

Definition ready78 k P B := 11+3*k<=mass P \/
 (11+2*k<=mass P /\ 4*k<mass P /\ limited78 3 B P).

Lemma limited_sub78 l P X B : limited78 l B P -> part80 X B -> limited78 l X P.
Proof.
 intros H [N I] p V. specialize (H p V).
 assert (M:incl (Meeting p X) (Meeting p B)).
 { intros v T;apply filter_In in T as [T Q];apply filter_In;auto. }
 pose proof (NoDup_incl_length (NoDup_filter _ N) M);unfold mass,Meeting,row in *;lia.
Qed.

Lemma two_way_side k P A B C S :
  0<=k -> joined80 P A -> joined80 A B -> ready78 k P B ->
  incl C A -> joined80 C (cheap_k k P B) -> 11<=mass (cheap_k k P B) ->
  (forall t, In t S <-> In t (points C) /\ In t (points (cheap_k k P B))) -> side_two C S.
Proof.
 intros Hk H J [M|(M&N&W)] I K L E.
 - exact (sparse_side_k _ _ _ _ _ _ Hk H M I K L E).
 - intros r R.
   assert (G:limited78 k P (cheap_k k P B)).
   { intros b V;apply filter_In in V as [_ V];apply Z.leb_le,V. }
   assert (U:part80 (cheap_k k P B) B) by (apply subfilter79,(left80 _ _ (rev80 _ _ J))).
   pose proof (two_way_upper _ _ _ _ _ _ (rev80 _ _ H)
     (keep80 _ _ _ _ J (self79 _ (left80 _ _ J)) U) (I _ R)
     G (limited_sub78 _ _ _ _ W U) M N ltac:(lia)) as X.
   pose proof (touch_twice _ _ _ K R ltac:(unfold mass,row in *;lia)).
   assert (V:Permutation (inter r S) (inter r (points (cheap_k k P B)))).
   { destruct (member_size _ _ (left80 _ _ K) _ R) as [_ Q].
     apply NoDup_Permutation;auto using inter_NoDup. intro t;rewrite !in_inter_iff,E.
     pose proof (member_Subset_points C r R t);tauto. }
   rewrite (Permutation_length V);lia.
Qed.

Theorem two_way_path kP kQ P A B Q :
  0<=kP -> 0<=kQ -> joined80 P A -> joined80 A B -> joined80 B Q ->
  ready78 kP P B -> ready78 kQ Q A ->
  11<=mass (cheap_k kQ Q A) -> 11<=mass (cheap_k kP P B) -> False.
Proof.
 intros HkP HkQ H J K M N X Y.
 assert (U:part80 (cheap_k kQ Q A) A) by (apply subfilter79,(left80 _ _ J)).
 assert (V:part80 (cheap_k kP P B) B) by (apply subfilter79,(left80 _ _ K)).
 pose proof (keep80 _ _ _ _ J U V) as L.
 set (S:=inter (points (cheap_k kQ Q A)) (points (cheap_k kP P B))).
 assert (E:forall t, In t S <-> In t (points (cheap_k kQ Q A)) /\ In t (points (cheap_k kP P B)))
    by (intro;apply in_inter_iff).
 pose proof (two_way_side kP _ _ _ _ _ HkP H J M (proj2 U) L Y E) as R.
 pose proof (two_way_side kQ _ _ _ _ S HkQ (rev80 _ _ K) (rev80 _ _ J) N (proj2 V) (rev80 _ _ L) X
   ltac:(intro t;rewrite E;tauto)) as T.
 pose proof (shared_support_cap _ _ _ L R T ltac:(apply inter_NoDup,points_NoDup) E).
 unfold mass,row in *;lia.
Qed.
