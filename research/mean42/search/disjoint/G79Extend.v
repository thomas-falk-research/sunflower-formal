(** Vary the ten-row middle group while holding nine rows fixed. *)
Require Export ElevenCut.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Lemma self79 A : Regular 4 A -> part80 A A.
Proof. intro U;split;[apply simple,U|apply incl_refl]. Qed.
Lemma subfilter79 A (f:row -> bool) : Regular 4 A -> part80 (filter f A) A.
Proof. intro U;split;[apply NoDup_filter,simple,U|intros x X;apply filter_In in X;tauto]. Qed.

Definition twice79 B (a:row) := Nat.leb 2 (length (inter a (points B))).
Lemma ten79 P A B Q : joined80 P A -> joined80 A B -> joined80 B Q ->
 11<=length P -> length B=10 -> 11<=length Q ->
 Disjoint (points P) (points B) -> Disjoint (points Q) (points A) ->
 length (filter (twice79 B) A)<=10.
Proof.
 intros H J K LP LB LQ D E.
 set (X:=filter (twice79 B) A). destruct (le_dec (length X) 10);auto.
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

Lemma one79 (v:row) x : length v<2 -> In x v -> incl v [x].
Proof.
 destruct v as [|u [|t w]];simpl;try lia;intros _ [<-|[]];apply incl_refl.
Qed.
Lemma vary79 A B L r s : joined80 A B -> length L=9 -> part80 (r::s::L) B ->
 forall a,In a A -> twice79 (r::L) a=true \/ twice79 (s::L) a=true.
Proof.
 intros J M P a I.
 pose proof (keep80 _ _ _ _ J (self79 _ (left80 _ _ J)) P) as K.
 pose proof (touch_twice _ _ _ K I ltac:(cbn [length];lia)) as T.
 unfold twice79. rewrite !Nat.leb_le.
 destruct (le_dec 2 (length (inter a (points (r::L)))));[tauto|].
 destruct (le_dec 2 (length (inter a (points (s::L)))));[tauto|].
 exfalso.
 assert (Y:exists y,In y L) by (destruct L;[discriminate|eexists;left;auto]).
 destruct Y as [y H].
 assert (Y1:In y (A++r::s::L)) by (apply in_app_iff;right;right;right;auto).
 destruct (meet_witness a y (proj2 K a y (in_or_app _ _ _ (or_introl I)) Y1)) as (x&X&Z).
 assert (C:forall u,In x (inter a (points (u::L)))).
 { intro;apply in_inter_iff;split;auto;apply in_points;exists y;split;auto;right;auto. }
 assert (N:NoDup a) by (apply (member_size _ _ (left80 _ _ J) a I)).
 assert (D:incl (inter a (points (r::s::L))) [x]).
 { intros t U. apply in_inter_iff in U as [V W]. apply in_points in W as (b&[E|E]&F).
   - apply (one79 (inter a (points (r::L))) x ltac:(lia) (C r)). apply in_inter_iff;split;auto.
     apply in_points;exists b;split;auto;left;auto.
   - apply (one79 (inter a (points (s::L))) x ltac:(lia) (C s)). apply in_inter_iff;split;auto.
     apply in_points;exists b;auto. }
 pose proof (NoDup_incl_length (inter_NoDup _ N) D);cbn [length] in *;lia.
Qed.
Lemma tally_four79 (f g h i:row -> bool) (A:Family) :
 (forall a,In a A -> f a=true \/ g a=true) ->
 (forall a,In a A -> f a=true \/ h a=true) ->
 (forall a,In a A -> f a=true \/ i a=true) ->
 (forall a,In a A -> g a=true \/ h a=true) ->
 (forall a,In a A -> g a=true \/ i a=true) ->
 (forall a,In a A -> h a=true \/ i a=true) ->
 3*length A<=length (filter f A)+length (filter g A)+length (filter h A)+length (filter i A).
Proof.
 induction A as [|a A IH];intros X Y Z U V W;[simpl;lia|].
 specialize (IH (fun v E=>X v (or_intror E)) (fun v E=>Y v (or_intror E)) (fun v E=>Z v (or_intror E))
   (fun v E=>U v (or_intror E)) (fun v E=>V v (or_intror E)) (fun v E=>W v (or_intror E))).
 specialize (X a (in_eq _ _));specialize (Y a (in_eq _ _));specialize (Z a (in_eq _ _)).
 specialize (U a (in_eq _ _));specialize (V a (in_eq _ _));specialize (W a (in_eq _ _)).
 cbn [filter length];destruct (f a),(g a),(h a),(i a);cbn [length];try lia;intuition congruence.
Qed.
