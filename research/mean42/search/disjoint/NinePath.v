(** One step below the 79-row exclusion. A path test for arbitrary families. *)
Require Export SeventyEight.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Lemma nine_cap P A B Q : joined80 P A -> joined80 A B -> joined80 B Q ->
 11<=length P -> length B=9 -> 11<=length Q ->
 Disjoint (points P) (points B) -> Disjoint (points Q) (points A) ->
 length (filter (twice79 B) A)<=11.
Proof.
 intros H J K LP LB LQ D E.
 set (X:=filter (twice79 B) A). destruct (le_dec (length X) 11);auto.
 assert (V:part80 X A) by (apply subfilter79,(left80 _ _ J)).
 pose proof (keep80 _ _ _ _ H (self79 _ (left80 _ _ H)) V) as H'.
 pose proof (keep80 _ _ _ _ J V (self79 _ (left80 _ _ K))) as J'.
 set (S:=inter (points X) (points B)).
 assert (U:forall t,In t S <-> In t (points X) /\ In t (points B)) by (intro;apply in_inter_iff).
 assert (E':Disjoint (points Q) (points X)).
 { intros x Y Z;apply in_points in Z as (a&I&L);apply (E x Y),in_points;exists a;split;[apply V|];auto. }
 pose proof (split_ge11 _ _ _ S (rev80 _ _ K) (rev80 _ _ J') LQ ltac:(unfold row in *;lia) E'
              ltac:(intro t;rewrite U;tauto)) as Y.
 assert (Z:side_two X S).
 { intros a I. pose proof (touch_twice _ _ _ (rev80 _ _ H') I LP).
   assert (R:2<=length (inter a (points B))) by (apply Nat.leb_le;apply filter_In in I;apply I).
   destruct (member_size _ _ (proj1 J') a (in_or_app _ _ _ (or_introl I))) as [T N].
   assert (W:NoDup (inter a (points P)++inter a (points B))).
   { apply cat_nodup;auto using inter_NoDup. intros x L M.
     apply in_inter_iff in L,M;apply (D x);tauto. }
   pose proof (NoDup_incl_length W (incl_app (inter_Subset_l a (points P)) (inter_Subset_l a (points B)))) as G.
   assert (C:Permutation (inter a S) (inter a (points B))).
   { apply NoDup_Permutation;auto using inter_NoDup. intro t;rewrite !in_inter_iff,U.
     pose proof (member_Subset_points X a I t);tauto. }
   rewrite (Permutation_length C);rewrite app_length in G;lia. }
 pose proof (shared_support_cap _ _ _ J' Z Y ltac:(apply inter_NoDup,points_NoDup) U);unfold row in *;lia.
Qed.

Lemma vary9 A B L r u s v : joined80 A B -> length L=7 -> part80 (r::u::s::v::L) B ->
 forall a,In a A -> twice79 (r::u::L) a=true \/ twice79 (s::v::L) a=true.
Proof.
 intros J M P a I.
 pose proof (keep80 _ _ _ _ J (self79 _ (left80 _ _ J)) P) as K.
 pose proof (touch_twice _ _ _ K I ltac:(cbn [length];lia)) as T.
 unfold twice79. rewrite !Nat.leb_le.
 destruct (le_dec 2 (length (inter a (points (r::u::L)))));[tauto|].
 destruct (le_dec 2 (length (inter a (points (s::v::L)))));[tauto|].
 exfalso.
 assert (Y:exists y,In y L) by (destruct L;[discriminate|eexists;left;auto]).
 destruct Y as [y H].
 assert (Y1:In y (A++r::u::s::v::L)) by (apply in_app_iff;do 5 right;auto).
 destruct (meet_witness a y (proj2 K a y (in_or_app _ _ _ (or_introl I)) Y1)) as (x&X&Z).
 assert (C:forall j k,In x (inter a (points (j::k::L)))).
 { intros;apply in_inter_iff;split;auto;apply in_points;exists y;split;auto;right;right;auto. }
 assert (N:NoDup a) by (apply (member_size _ _ (left80 _ _ J) a I)).
 assert (D:incl (inter a (points (r::u::s::v::L))) [x]).
 { intros t U. apply in_inter_iff in U as [V W]. apply in_points in W as (b&G&F).
   assert (E:In b (r::u::L) \/ In b (s::v::L)) by (cbn [In] in *;tauto).
   destruct E as [E|E].
   - apply (one79 (inter a (points (r::u::L))) x ltac:(lia) (C r u)). apply in_inter_iff;split;auto.
     apply in_points;exists b;auto.
   - apply (one79 (inter a (points (s::v::L))) x ltac:(lia) (C s v)). apply in_inter_iff;split;auto.
     apply in_points;exists b;auto. }
 pose proof (NoDup_incl_length (inter_NoDup _ N) D);cbn [length] in *;lia.
Qed.

Local Open Scope Z_scope.
Lemma remove_heavy9 P B : mass (cheap79 P B)<mass B ->
 exists b X,Permutation B (b::X) /\ 2<=mass (Meeting b P).
Proof.
 intro L. destruct (split_list B (fun b=>2<=mass (Meeting b P))) as [H|H].
 - intros b _;destruct (Z_le_dec 2 (mass (Meeting b P)));tauto.
 - destruct H as (b&I&V). apply in_split in I as (C&D&->).
   exists b,(C++D);split;[apply Permutation_sym,Permutation_middle|auto].
 - assert (E:cheap79 P B=B).
   { clear L. induction B as [|b B IH];[reflexivity|]. unfold cheap79 in *;cbn [filter].
     rewrite (proj2 (Z.leb_le (mass (Meeting b P)) 1) ltac:(specialize (H _ (in_eq _ _));lia)). f_equal;apply IH;intros;apply H;right;auto. }
   rewrite E in L;lia.
Qed.

Lemma heavy_cut9 P A B Q : joined80 P A -> joined80 A B -> joined80 B Q ->
 13<=mass P -> 15<=mass A -> 16<=mass B -> 11<=mass Q ->
 lack B P<=mass P+mass B-20 -> Disjoint (points Q) (points A) -> 15<=mass (cheap79 P B).
Proof.
 intros H J K MP MA MB MQ T D.
 destruct (Z_le_dec 15 (mass (cheap79 P B)));auto;exfalso.
 destruct (remove_heavy9 P B ltac:(lia)) as (b&X&R&C).
 assert (E:mass (cheap79 P X)<=mass (cheap79 P B)).
 { unfold cheap79,mass;apply Nat2Z.inj_le,NoDup_incl_length.
   - apply NoDup_filter,(NoDup_cons_iff b X);apply (Permutation_NoDup R),simple,(left80 _ _ K).
   - intros v V;apply filter_In in V as [I F];apply filter_In;split;auto.
     apply (Permutation_in _ (Permutation_sym R));right;auto. }
 assert (MX:mass B=mass X+1) by (pose proof (Permutation_length R);unfold mass in *;cbn [length] in *;lia).
 destruct (remove_heavy9 P X ltac:(lia)) as (c&Y&S&V).
 assert (MY:mass X=mass Y+1) by (pose proof (Permutation_length S);unfold mass in *;cbn [length] in *;lia).
 assert (W:Permutation B (b::c::Y)) by (eapply Permutation_trans;[exact R|apply perm_skip;exact S]).
 assert (I:incl Y B) by (intros v F;apply (Permutation_in _ (Permutation_sym W));right;right;auto).
 assert (N:NoDup Y).
 { pose proof (Permutation_NoDup W (simple _ (left80 _ _ K))) as G.
   apply NoDup_cons_iff in G as [_ G];apply NoDup_cons_iff in G;tauto. }
 assert (Z:lack B P=mass (Meeting b P)+ (mass (Meeting c P)+lack Y P)).
 { unfold lack;rewrite (tsum_perm _ _ _ W);reflexivity. }
 destruct (prune80 P 11 Y N ltac:(lia) ltac:(lia)) as (U&[NU IU]&LU&GU).
 assert (PB:part80 U B) by (split;auto;exact (incl_tran IU I)).
 pose proof (clean_count P U) as L. rewrite lack_flip in L.
 pose proof (left80 _ _ H) as R1. pose proof (self79 _ (left80 _ _ J)) as R2.
 apply (no_path_ge11 _ _ _ _ (keep80 _ _ _ _ H (subfilter79 _ (fun r=>forallb (disjf r) U) R1) R2)
   (keep80 _ _ _ _ J R2 PB) (keep80 _ _ _ _ K PB (self79 _ (left80 _ _ (rev80 _ _ K)))));
   auto;try (unfold isolated,mass,row in *;lia).
 intros x V1 V2;apply in_points in V1 as (p&P1&P2);apply in_points in V2 as (u&U1&U2).
 apply iso_spec in P1 as [_ P1];apply (P1 _ U1 x);auto.
Qed.

Lemma outside9 T L (k:nat) : NoDup (T:Family) -> NoDup L ->
 mass L + Z.of_nat k<=mass T ->
 exists X, length X=k /\ incl X T /\ NoDup (X++L).
Proof.
 intros N M. induction k as [|k IH];intro G.
 - exists [];split;[auto|split;[apply incl_nil|auto]].
 - destruct (IH ltac:(lia)) as (X&S&I&W).
   destruct (choose79 _ (X++L) N ltac:(unfold mass,row in *;rewrite app_length;lia)) as (x&V&Y).
   exists (x::X);split;[simpl;auto|]. split;[intros v [<-|U];auto|constructor;auto].
Qed.

Lemma count_pair9 P A B Q L u v :
 joined80 P A -> joined80 A B -> joined80 B Q ->
 13<=mass P -> 11<=mass Q -> Disjoint (points Q) (points A) ->
 length L=7%nat -> lack L P<=mass P-13 -> part80 (u::v::L) B ->
 In u (cheap79 P B) -> In v (cheap79 P B) ->
 (length (filter (twice79 (u::v::L)) A)<=11)%nat.
Proof.
 intros H J K MP MQ D M E W U V. apply filter_In in U,V.
 destruct U as [_ U];destruct V as [_ V];apply Z.leb_le in U,V.
 set (X:=isolated P (u::v::L)).
 assert (Y:part80 X P) by (apply subfilter79,(left80 _ _ H)).
 assert (Z:11<=mass X).
 { pose proof (clean_count P (u::v::L)) as T. rewrite lack_flip in T.
   change (mass P<=mass X+(mass (Meeting u P)+(mass (Meeting v P)+lack L P))) in T;lia. }
 pose proof (self79 _ (left80 _ _ J)) as R.
 apply (nine_cap _ _ _ _ (keep80 _ _ _ _ H Y R) (keep80 _ _ _ _ J R W)
   (keep80 _ _ _ _ K W (self79 _ (left80 _ _ (rev80 _ _ K)))));auto;
   try (unfold mass,row in *;cbn [length];lia).
 intros x V1 V2;apply in_points in V1 as (p&P1&P2);apply in_points in V2 as (r&U1&U2).
 apply iso_spec in P1 as [_ P1];apply (P1 _ U1 x);auto.
Qed.

Lemma drop9 (x:row) X Y : NoDup (x::X) -> part80 Y X -> part80 Y (x::X).
Proof. intros _ [N I];split;auto;intros v V;right;auto. Qed.
Lemma keep9 (x:row) X Y : NoDup (x::X) -> part80 Y X -> part80 (x::Y) (x::X).
Proof.
 intros H [N I];apply NoDup_cons_iff in H as [H _].
 split;[constructor;auto|intros v [<-|V];[left|right];auto].
Qed.
Lemma trans9 X Y B : part80 X Y -> part80 Y B -> part80 X B.
Proof. intros [N I] [_ J];split;auto;exact (incl_tran I J). Qed.
Ltac select9 W :=
 eapply trans9;[|exact W];pose proof (proj1 W) as NW;
 repeat first [apply (conj NW (incl_refl _))|
   apply keep9;[exact NW|apply NoDup_cons_iff in NW as [_ NW]]|
   apply drop9;[exact NW|apply NoDup_cons_iff in NW as [_ NW]]].
Theorem four_pairs9 P A B Q : joined80 P A -> joined80 A B -> joined80 B Q ->
 13<=mass P -> 15<=mass A -> 16<=mass B -> 11<=mass Q ->
 lack B P<=mass P+mass B-20 -> Disjoint (points Q) (points A) -> False.
Proof.
 intros H J K MP MA MB MQ T D.
 pose proof (heavy_cut9 _ _ _ _ H J K MP MA MB MQ T D) as G.
 pose proof (simple _ (left80 _ _ K)) as N.
 destruct (prune80 P 7 B N ltac:(lia) ltac:(lia)) as (L&[NL I]&M&E).
 assert (Y:length L=7%nat) by (unfold mass in M;lia).
 assert (Z:lack L P<=mass P-13) by lia.
 destruct (outside9 (cheap79 P B) L 8 (NoDup_filter _ N) NL ltac:(lia)) as (X&V&R&O).
 assert (W:part80 (X++L) B).
 { split;auto;intros x U;apply in_app_iff in U as [U|U];auto;apply R,filter_In in U;tauto. }
 destruct X as [|a [|b [|c [|d [|e [|f [|g [|h [|x X]]]]]]]]];try discriminate.
 cbn [app] in W.
 pose proof (count_pair9 _ _ _ _ _ a b H J K MP MQ D Y Z ltac:(select9 W)
      ltac:(apply R;cbn [In];tauto) ltac:(apply R;cbn [In];tauto)).
 pose proof (count_pair9 _ _ _ _ _ c d H J K MP MQ D Y Z ltac:(select9 W)
      ltac:(apply R;cbn [In];tauto) ltac:(apply R;cbn [In];tauto)).
 pose proof (count_pair9 _ _ _ _ _ e f H J K MP MQ D Y Z ltac:(select9 W)
      ltac:(apply R;cbn [In];tauto) ltac:(apply R;cbn [In];tauto)).
 pose proof (count_pair9 _ _ _ _ _ g h H J K MP MQ D Y Z ltac:(select9 W)
      ltac:(apply R;cbn [In];tauto) ltac:(apply R;cbn [In];tauto)).
 pose proof (tally_four79 _ _ _ _ A
  (vary9 _ _ _ a b c d J Y ltac:(select9 W))
  (vary9 _ _ _ a b e f J Y ltac:(select9 W))
  (vary9 _ _ _ a b g h J Y ltac:(select9 W))
  (vary9 _ _ _ c d e f J Y ltac:(select9 W))
  (vary9 _ _ _ c d g h J Y ltac:(select9 W))
  (vary9 _ _ _ e f g h J Y ltac:(select9 W))).
 unfold mass,row in *;lia.
Qed.

(** A quantitative obstruction on a general four-group path. *)
Theorem path20_26 P A B Q : joined80 P A -> joined80 A B -> joined80 B Q ->
 13<=mass P -> 15<=mass A -> 16<=mass B -> 11<=mass Q ->
 20<=mass P+mass B-lack P B -> 26<=mass A+mass Q-lack A Q -> False.
Proof.
 intros H J K MP MA MB MQ D E.
 destruct (prune80 Q 15 _ (simple _ (left80 _ _ J)) MA ltac:(lia)) as (a&I&LA&WA).
 set (q:=isolated Q a).
 assert (Y:part80 q Q) by (apply subfilter79,(left80 _ _ (rev80 _ _ K))).
 assert (S:11<=mass q).
 { pose proof (clean_count Q a) as T. rewrite lack_flip in T;unfold q;lia. }
 pose proof (self79 _ (left80 _ _ K)) as V.
 apply (four_pairs9 _ _ _ _ (keep80 _ _ _ _ H (self79 _ (left80 _ _ H)) I) (keep80 _ _ _ _ J I V)
   (keep80 _ _ _ _ K V Y));auto;try lia;[rewrite lack_flip;lia|].
 intros x W T. apply in_points in W as (r&Z&U);apply in_points in T as (s&A1&A2).
 apply iso_spec in Z as [_ Z]. apply (Z _ A1 x);auto.
Qed.

Corollary no_16_16_16_15 P A B Q : joined80 P A -> joined80 A B -> joined80 B Q ->
 mass P=16 -> mass A=16 -> mass B=16 -> mass Q=15 ->
 lack P B=12 -> lack A Q=0 -> False.
Proof.
 intros H J K M N R T D E. apply (path20_26 _ _ _ _ H J K);lia.
Qed.
