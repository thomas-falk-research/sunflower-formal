(** Four one-row extensions of nine common rows. *)
Require Export G79Extend.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.

Definition cheap79 P B := filter (fun r=>mass (Meeting r P)<=?1) B.
Lemma cheap_count P B : 2*mass B<=mass (cheap79 P B)+mass (isolated B P)+lack B P.
Proof.
 unfold cheap79,isolated,lack. induction B as [|b B IH];unfold mass in *;cbn [filter length tally] in *;[lia|].
 destruct (forallb (disjf b) P) eqn:G.
 - destruct (Z.leb_spec (Z.of_nat (length (Meeting b P))) 1);cbn [length];lia.
 - assert (L:length (Meeting b P)<>0%nat).
   { intro Z. apply length_zero_iff_nil in Z.
     assert (J:forallb (disjf b) P=true).
     { apply forallb_forall;intros y Y;rewrite disjf_correct.
       rewrite <-disjointb_correct;destruct (disjointb b y) eqn:E;auto.
       assert (V:In y (Meeting b P)) by (unfold Meeting;apply filter_In;rewrite E;auto).
       rewrite Z in V;contradiction. }
     congruence. }
   destruct (Z.leb_spec (Z.of_nat (length (Meeting b P))) 1);cbn [length];lia.
Qed.
Lemma choose79 (X L:Family) : NoDup X -> mass L<mass X -> exists r,In r X /\ ~In r L.
Proof.
 intros N D. destruct (split_list X (fun r=>~In r L)) as [H|H];auto.
 - intros r _;destruct (in_dec (list_eq_dec Nat.eq_dec) r L);tauto.
 - assert (I:incl X L).
   { intros r R;destruct (in_dec (list_eq_dec Nat.eq_dec) r L);auto;exfalso;apply (H r R);auto. }
   pose proof (NoDup_incl_length N I);unfold mass in *;lia.
Qed.
Lemma extend79 P A B Q L r : joined80 P A -> joined80 A B -> joined80 B Q ->
 12<=mass P -> 11<=mass Q -> Disjoint (points Q) (points A) ->
 part80 L (isolated B P) -> mass L=9 -> In r (cheap79 P B) -> ~In r L ->
 (length (filter (twice79 (r::L)) A)<=10)%nat.
Proof.
 intros H J K MP MQ D [N I] M R G.
 apply filter_In in R as [R V]. apply Z.leb_le in V.
 assert (Y:part80 (r::L) B).
 { split;[constructor;auto|intros y [<-|Y];auto;apply I,iso_spec in Y;tauto]. }
 set (X:=isolated P [r]).
 assert (W:part80 X P) by (apply subfilter79,(left80 _ _ H)).
 assert (Z:11<=mass X).
 { pose proof (clean_count P [r]) as T. rewrite lack_flip in T.
   change (mass P<=mass X+(mass (Meeting r P)+0)) in T;lia. }
 apply (ten79 _ _ _ _ (keep80 _ _ _ _ H W (self79 _ (left80 _ _ J)))
  (keep80 _ _ _ _ J (self79 _ (left80 _ _ J)) Y)
  (keep80 _ _ _ _ K Y (self79 _ (left80 _ _ (rev80 _ _ K)))));auto;
   try (unfold mass,row in *;cbn [length];lia).
 intros x U T. apply in_points in U as (p&E&V1);apply in_points in T as (b&F&V2).
 apply iso_spec in E as [E E']. destruct F as [<-|F].
 - apply (E' r (in_eq _ _) x);auto.
 - apply I,iso_spec in F as [_ F]. apply (F p E x);auto.
Qed.
Theorem four_extensions P A B Q : joined80 P A -> joined80 A B -> joined80 B Q ->
 12<=mass P -> 14<=mass A -> 14<=mass B -> 11<=mass Q ->
 lack B P<=mass B-9 -> Disjoint (points Q) (points A) -> False.
Proof.
 intros H J K MP MA MB MQ V D.
 pose proof (left80 _ _ K) as U.
 pose proof (clean_count B P).
 destruct (take_rows (isolated B P) 9 (reg_filter _ _ _ U) ltac:(unfold mass,row in *;lia)) as (T&M&I).
 set (L:=firstn 9 (isolated B P)) in *.
 assert (W:part80 L (isolated B P)) by (split;auto;apply simple,T).
 assert (N:NoDup (cheap79 P B)) by (apply NoDup_filter,simple,U).
 assert (EL:mass (isolated B P)<=10).
 { destruct (Z_le_dec (mass (isolated B P)) 10);auto;exfalso.
   pose proof (subfilter79 B (fun r=>forallb (disjf r) P) U) as Y.
   change (part80 (isolated B P) B) in Y.
   apply (no_path_ge11 _ _ _ _ H (keep80 _ _ _ _ J (self79 _ (left80 _ _ J)) Y)
      (keep80 _ _ _ _ K Y (self79 _ (left80 _ _ (rev80 _ _ K)))));auto;
     try (unfold mass,row in *;lia).
   intros x X Z;apply in_points in X as (p&P1&P2);apply in_points in Z as (b&B1&B2).
   apply iso_spec in B1 as [_ B1]. apply (B1 p P1 x);auto. }
 assert (C:13<=mass (cheap79 P B)) by (pose proof (cheap_count P B);lia).
 destruct (choose79 _ L N ltac:(unfold mass,row in *;lia)) as (r&R&R').
 destruct (choose79 _ (r::L) N ltac:(unfold mass,row in *;cbn [length];lia)) as (s&S&S').
 destruct (choose79 _ (s::r::L) N ltac:(unfold mass,row in *;cbn [length];lia)) as (t&O&O').
 destruct (choose79 _ (t::s::r::L) N ltac:(unfold mass,row in *;cbn [length];lia)) as (q&Q1&Q2).
 pose proof (extend79 _ _ _ _ _ _ H J K MP MQ D W ltac:(unfold mass;lia) Q1 ltac:(cbn [In] in Q2;tauto)).
 pose proof (extend79 _ _ _ _ _ _ H J K MP MQ D W ltac:(unfold mass;lia) R R').
 pose proof (extend79 _ _ _ _ _ _ H J K MP MQ D W ltac:(unfold mass;lia) S ltac:(simpl in *;tauto)).
 pose proof (extend79 _ _ _ _ _ _ H J K MP MQ D W ltac:(unfold mass;lia) O ltac:(simpl in *;tauto)).
 assert (Z:forall u v, In u (cheap79 P B) -> In v (cheap79 P B) -> ~In u (v::L) -> ~In v L ->
    part80 (u::v::L) B).
 { intros u v E F G Y;apply filter_In in E,F. split.
   - constructor;auto;constructor;auto;apply W.
   - intros x [<-|[<-|X]];try tauto;apply I,iso_spec in X;tauto. }
 pose proof (tally_four79 _ _ _ _ A
  (vary79 _ _ _ _ _ J M (Z _ _ Q1 O ltac:(cbn [In] in Q2;cbn [In];tauto) ltac:(cbn [In] in O';cbn [In];tauto)))
  (vary79 _ _ _ _ _ J M (Z _ _ Q1 S ltac:(cbn [In] in Q2;cbn [In];tauto) ltac:(cbn [In] in S';cbn [In];tauto)))
  (vary79 _ _ _ _ _ J M (Z _ _ Q1 R ltac:(cbn [In] in Q2;cbn [In];tauto) R'))
  (vary79 _ _ _ _ _ J M (Z _ _ O S ltac:(simpl in *;cbn [In];tauto) ltac:(simpl in *;cbn [In];tauto)))
  (vary79 _ _ _ _ _ J M (Z _ _ O R ltac:(simpl in *;cbn [In];tauto) R'))
  (vary79 _ _ _ _ _ J M (Z _ _ S R S' R'))).
 unfold mass,row in *;lia.
Qed.
