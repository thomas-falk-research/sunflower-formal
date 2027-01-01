(** A reversed two-way test followed by deletion of a single witness.
    This applies to arbitrary joined groups, without any graph template. *)
Require Export WBound.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.

Lemma private_pair77 k P A B r :
 joined80 A P -> In r A -> limited78 k P B -> 11+k<=mass P ->
 (length (inter r (points P))<=2)%nat ->
 Disjoint (inter r (points P)) (points B).
Proof.
 intros J R H M L x X Y. apply in_points in Y as (b&I&Z).
 set (U:=isolated P [b]).
 assert (D:11<=mass U).
 { pose proof (clean_count P [b]) as E;rewrite lack_flip in E.
   change (mass P<=mass U+(mass (Meeting b P)+0)) in E.
   specialize (H _ I);lia. }
 assert (F:part80 U P) by (apply subfilter79,(left80 _ _ (rev80 _ _ J))).
 pose proof (touch_twice _ _ r (keep80 _ _ _ _ J (self79 _ (left80 _ _ J)) F)
   R ltac:(unfold mass,row in *;lia)) as T.
 assert (V:incl (x::inter r (points U)) (inter r (points P))).
 { intros y [<-|Y];auto;apply in_inter_iff in Y as [Y K].
   apply left_over78 in K. apply in_inter_iff;tauto. }
 assert (N:NoDup (x::inter r (points U))).
 { constructor.
   - intro E;apply in_inter_iff in E as [_ E];apply left_over78 in E as [_ W].
     apply W,in_points;exists b;split;auto;left;auto.
   - apply inter_NoDup,(member_size _ _ (left80 _ _ J) _ R). }
 pose proof (NoDup_incl_length N V);cbn [length] in *;lia.
Qed.

Theorem reverse_upper77 k l P A B r :
 joined80 A P -> joined80 A B -> In r A ->
 limited78 k P B -> limited78 l B P ->
 0<=k -> 11+k<=mass P -> 3*k<mass P -> 11+2*l<=mass B -> 4*l<mass B ->
 (length (inter r (points B))<=2)%nat.
Proof.
 intros J K R H G O M C N D.
 pose proof (two_way_upper _ _ _ _ _ _ K J R G H N D C) as L.
 pose proof (private_pair77 _ _ _ _ _ J R H M L) as V.
 destruct (member_size _ _ (left80 _ _ J) _ R) as [U W].
 pose proof (touch_twice _ _ _ J R ltac:(unfold mass,row in *;lia)) as T.
 assert (Y:NoDup (inter r (points P)++inter r (points B))).
 { apply cat_nodup;auto using inter_NoDup. intros x X E;apply in_inter_iff in E;apply (V x X);tauto. }
 pose proof (NoDup_incl_length Y (incl_app (inter_Subset_l _ _) (inter_Subset_l _ _))).
 rewrite app_length in *;lia.
Qed.

Theorem reverse_cap77 k l P A B :
 joined80 P A -> joined80 A B -> ~offer78 A B ->
 limited78 l B P -> 0<=k -> 11+k<=mass P -> 3*k<mass P ->
 mass (cheap_k k P B)<=Z.max 10 (Z.max (10+2*l) (4*l)).
Proof.
 intros J K V H O M C. set (X:=cheap_k k P B).
 destruct (Z_le_dec (mass X) (Z.max 10 (Z.max (10+2*l) (4*l))));auto.
 exfalso;apply V.
 assert (I:part80 X B) by (apply subfilter79,(left80 _ _ (rev80 _ _ K))).
 exists X. split;auto. split;[lia|]. intros r R.
 assert (U:limited78 k P X) by (intros b Y;apply filter_In in Y as [_ Y];apply Z.leb_le,Y).
 apply (reverse_upper77 _ _ _ _ _ _ (rev80 _ _ J) (keep80 _ _ _ _ K
   (self79 _ (left80 _ _ K)) I) R U (limited_sub78 _ _ _ _ H I));lia.
Qed.

Definition ceiling77 p b l k :=
 if 11+3*k<=?p then 10
 else if (11+2*k<=?p) && (4*k<?p) then Z.max 10 (3*l)
 else if (11+k<=?p) && (3*k<?p) then Z.max 10 (Z.max (10+2*l) (4*l))
 else b.

Lemma cheap_bound77 k l P A B :
 joined80 P A -> joined80 A B -> ~offer78 A B -> limited78 l B P -> 0<=k ->
 mass (cheap_k k P B)<=ceiling77 (mass P) (mass B) l k.
Proof.
 intros J K O H M. set (X:=cheap_k k P B).
 assert (I:part80 X B) by (apply subfilter79,(left80 _ _ (rev80 _ _ K))).
 unfold ceiling77. destruct (Z.leb_spec (11+3*k) (mass P)) as [T|T].
 - destruct (Z_le_dec (mass X) 10);auto;exfalso;apply O;exists X.
   split;auto;split;[lia|]. intros r R. apply (sparse_upper_k _ _ _ _ _ M J T R).
 - destruct ((11+2*k<=?mass P) && (4*k<?mass P))%bool eqn:F.
   + apply andb_true_iff in F as [U V];apply Z.leb_le in U;apply Z.ltb_lt in V.
     destruct (Z_le_dec (mass X) (Z.max 10 (3*l)));auto;exfalso;apply O;exists X.
     split;auto;split;[lia|]. intros r R.
     assert (L:limited78 k P X) by (intros b Y;apply filter_In in Y as [_ Y];apply Z.leb_le,Y).
     apply (two_way_upper _ _ _ _ _ _ (rev80 _ _ J) (keep80 _ _ _ _ K
       (self79 _ (left80 _ _ K)) I) R L (limited_sub78 _ _ _ _ H I));lia.
   + destruct ((11+k<=?mass P) && (3*k<?mass P))%bool eqn:G.
     * apply andb_true_iff in G as [U V];apply Z.leb_le in U;apply Z.ltb_lt in V.
       exact (reverse_cap77 _ _ _ _ _ J K O H M U V).
     * unfold mass;apply Nat2Z.inj_le,NoDup_incl_length;apply I.
Qed.

Fixpoint tail77 (n:nat) (c:Z->Z) b :=
 match n with
 | O => 0
 | S t => tail77 t c b + Z.max 0 (b-Z.max 11 (c (Z.of_nat t)))
 end.

Lemma tail_base77 n c : tail77 n c 11=0.
Proof. induction n;cbn [tail77];lia. Qed.

Lemma tail_step77 n c b m : 0<=m ->
 (forall k, m<=k -> b<=c k) ->
 tail77 n c b<=tail77 n c (b-1)+Z.min (Z.of_nat n) m.
Proof.
 intros M V. induction n as [|n IH];cbn [tail77].
 - change (0<=0+Z.min 0 m);lia.
 - rewrite Nat2Z.inj_succ.
   destruct (Z_le_dec m (Z.of_nat n)) as [K|K];[specialize (V _ K)|];lia.
Qed.

Lemma max_row77 (f:list nat->Z) (L:Family) : L<>[] ->
 exists r,In r L /\ forall v,In v L -> f v<=f r.
Proof.
 induction L as [|a L IH];[contradiction|]. intro Z.
 destruct L as [|x L].
 - exists a;split;[left;auto|intros v [<-|[]];lia].
 - destruct (IH ltac:(discriminate)) as (r&I&H).
   destruct (Z_le_dec (f a) (f r)).
   + exists r;split;[right;auto|intros v [<-|V];auto].
   + exists a;split;[left;auto|intros v [<-|V];[lia|specialize (H _ V);lia]].
Qed.

Lemma peel_all77 P A B n c : joined80 P A -> joined80 A B ->
 ~offer78 A B -> 11<=mass B -> (forall k, 0<=k -> mass (cheap_k k P B)<=c k) ->
 mass P-10+tail77 n c (mass B)<=lack B P.
Proof.
 intros J K O M V.
 assert (E:exists t:nat,mass B=11+Z.of_nat t) by (exists (Z.to_nat (mass B-11));lia).
 destruct E as (t&E). revert B K O M V E. induction t as [|t IH];intros B K O M V E.
 - replace (mass B) with 11 by lia. rewrite tail_base77,Z.add_0_r.
   apply (blocked78 _ _ _ _ J K O (self79 _ (left80 _ _ (rev80 _ _ K))) M).
 - pose proof (left80 _ _ (rev80 _ _ K)) as U.
   assert (Y:B<>[]) by (intro R;subst B;unfold mass in M;cbn in M;lia).
   destruct (max_row77 (fun r=>mass (Meeting r P)) _ Y) as (r&R&H).
   assert (N:0<=mass (Meeting r P)) by (unfold mass;lia).
   assert (C:forall k,mass (Meeting r P)<=k -> mass B<=c k).
   { intros k Z. specialize (V k ltac:(lia)).
     assert (W:incl B (cheap_k k P B)).
     { intros v I;apply filter_In;split;auto;apply Z.leb_le;specialize (H _ I);lia. }
     pose proof (NoDup_incl_length (simple _ U) W);unfold mass,row in *;lia. }
   pose proof (tail_step77 n _ _ _ N C) as S.
   apply in_split in R as (L&Q&->).
   assert (W:Permutation (L++r::Q) (r::L++Q)) by (apply Permutation_sym,Permutation_middle).
   pose proof (Permutation_NoDup W (simple _ U)) as D. apply NoDup_cons_iff in D as [_ D].
   assert (I:part80 (L++Q) (L++r::Q)).
   { split;[auto|intros v X;rewrite in_app_iff in *;cbn [In];tauto]. }
   assert (V1:forall k, 0<=k -> mass (cheap_k k P (L++Q))<=c k).
   { intros k G;apply Z.le_trans with (mass (cheap_k k P (L++r::Q)));auto.
     unfold mass;apply Nat2Z.inj_le,NoDup_incl_length;[apply NoDup_filter,D|].
     intros v X;apply filter_In in X as [X Y1];apply filter_In;split;auto;apply I;auto. }
   assert (M1:mass (L++r::Q)=mass (L++Q)+1) by (unfold mass;rewrite !app_length;cbn [length];lia).
   assert (O1:~offer78 A (L++Q)).
   { intros (X&[I1 I2]&G&T);apply O;exists X;split;auto;split;auto;apply (incl_tran I2 (proj2 I)). }
   specialize (IH _ (keep80 _ _ _ _ K (self79 _ (left80 _ _ K)) I) O1 ltac:(lia) V1 ltac:(lia)).
   replace (mass (L++r::Q)-1) with (mass (L++Q)) in S by lia.
   unfold lack in *;rewrite (tsum_perm _ _ _ W);cbn [tally];lia.
Qed.

Theorem price_paid77 P A B l h : joined80 P A -> joined80 A B ->
 11<=mass B -> limited78 l B P -> limited78 h P B -> ~offer78 A B ->
 let cap:=ceiling77 (mass P) (mass B) l in
 mass B<=cap h /\ mass P-10+tail77 (Z.to_nat h) cap (mass B)<=lack P B.
Proof.
 intros J K M G H O cap.
 assert (V:forall k,0<=k -> mass (cheap_k k P B)<=cap k)
   by (intros k T;apply (cheap_bound77 _ _ _ _ _ J K O G T)).
 split.
 - assert (N:0<=h).
   { destruct B as [|r B];[unfold mass in M;cbn in M;lia|].
     specialize (H r (in_eq _ _));unfold mass in H;lia. }
   assert (W:incl B (cheap_k h P B)).
   { intros v I;apply filter_In;split;auto;apply Z.leb_le;auto. }
   pose proof (NoDup_incl_length (simple _ (left80 _ _ (rev80 _ _ K))) W).
   specialize (V _ N);unfold mass,row in *;lia.
 - rewrite lack_flip;apply (peel_all77 _ _ _ _ _ J K O M V).
Qed.
