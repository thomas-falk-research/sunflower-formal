(** Cross-diagonal rows with at most one meeting. *)
Require Export NinePath.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.

Lemma cheap_point B P x : In x (points (cheap79 P B)) ->
 exists b, In x b /\ mass (Meeting b P)<=1.
Proof.
 intro I. apply in_points in I as (b&H&X). apply filter_In in H as [_ H].
 exists b;split;auto;apply Z.leb_le,H.
Qed.
Lemma sparse_upper P A B r : joined80 P A -> 14<=mass P -> In r A ->
 (length (inter r (points (cheap79 P B)))<=2)%nat.
Proof.
 intros J L R.
 pose proof (member_size _ _ (left80 _ _ (rev80 _ _ J)) _ R) as [M N].
 set (S:=points (cheap79 P B)).
 destruct (inter r S) as [|x [|y [|z l]]] eqn:W;try (simpl;lia).
 assert (T:NoDup ([x;y;z])).
 { pose proof (inter_NoDup S N) as U. rewrite W in U.
   apply (NoDup_app_remove_r _ l);exact U. }
 assert (I:incl [x;y;z] (inter r S)) by (rewrite W;intros t;cbn [In];tauto).
 assert (C:incl [x;y;z] S) by (intros t V;apply I,in_inter_iff in V;tauto).
 destruct (cheap_point B P x (C _ ltac:(left;auto))) as (b&X&H).
 destruct (cheap_point B P y (C _ ltac:(right;left;auto))) as (c&Y&K).
 destruct (cheap_point B P z (C _ ltac:(right;right;left;auto))) as (d&Z&O).
 set (U:=isolated P [b;c;d]).
 assert (D:11<=mass U).
 { pose proof (clean_count P [b;c;d]) as E. rewrite lack_flip in E.
   change (mass P<=mass U+(mass (Meeting b P)+(mass (Meeting c P)+(mass (Meeting d P)+0)))) in E;lia. }
 pose proof (self79 _ (left80 _ _ (rev80 _ _ J))) as A1.
 assert (F:part80 U P) by (apply subfilter79,(left80 _ _ J)).
 pose proof (touch_twice _ _ r (keep80 _ _ _ _ (rev80 _ _ J) A1 F) R ltac:(unfold mass in D;lia)) as V.
 assert (ND:NoDup ([x;y;z]++inter r (points U))).
 { apply cat_nodup;auto using inter_NoDup. intros t G E.
   apply in_inter_iff in E as [_ E];apply in_points in E as (p&P1&P2).
   apply iso_spec in P1 as [_ P1]. destruct G as [<-|[<-|[<-|[]]]].
   - apply (P1 b ltac:(left;auto) x);auto.
   - apply (P1 c ltac:(right;left;auto) y);auto.
   - apply (P1 d ltac:(right;right;left;auto) z);auto. }
 pose proof (NoDup_incl_length ND (incl_app (incl_tran I (inter_Subset_l r S))
       (inter_Subset_l r (points U)))) as G. rewrite app_length in G;cbn [length] in G;lia.
Qed.

Lemma sparse_side P A B C S : joined80 P A -> 14<=mass P ->
 incl C A -> joined80 C (cheap79 P B) -> 11<=mass (cheap79 P B) ->
 (forall t,In t S <-> In t (points C) /\ In t (points (cheap79 P B))) -> side_two C S.
Proof.
 intros H L I J M E r R. pose proof (sparse_upper _ _ B _ H L (I _ R)) as X.
 pose proof (touch_twice _ _ _ J R ltac:(unfold mass,row in *;lia)).
 assert (V:Permutation (inter r S) (inter r (points (cheap79 P B)))).
 { destruct (member_size _ _ (left80 _ _ J) _ R) as [_ N].
   apply NoDup_Permutation;auto using inter_NoDup. intro t;rewrite !in_inter_iff,E.
   pose proof (member_Subset_points C r R t);tauto. }
 rewrite (Permutation_length V);lia.
Qed.

Theorem sparse_path P A B Q : joined80 P A -> joined80 A B -> joined80 B Q ->
 14<=mass P -> 14<=mass Q ->
 11<=mass (cheap79 Q A) -> 11<=mass (cheap79 P B) -> False.
Proof.
 intros H J K M N X Y.
 assert (U:part80 (cheap79 Q A) A) by (apply subfilter79,(left80 _ _ J)).
 assert (V:part80 (cheap79 P B) B) by (apply subfilter79,(left80 _ _ K)).
 pose proof (keep80 _ _ _ _ J U V) as L.
 set (S:=inter (points (cheap79 Q A)) (points (cheap79 P B))).
 assert (E:forall t,In t S <-> In t (points (cheap79 Q A)) /\ In t (points (cheap79 P B)))
   by (intro;apply in_inter_iff).
 pose proof (sparse_side _ _ _ _ _ H M (proj2 U) L Y E) as R.
 pose proof (sparse_side _ _ _ _ S (rev80 _ _ K) N (proj2 V) (rev80 _ _ L) X
   ltac:(intro t;rewrite E;tauto)) as T.
 pose proof (shared_support_cap _ _ _ L R T ltac:(apply inter_NoDup,points_NoDup) E).
 unfold mass,row in *;lia.
Qed.

Lemma two_meetings P B : 2*(mass B-mass (cheap79 P B))<=lack B P.
Proof.
 unfold cheap79,lack. induction B as [|b B IH];unfold mass in *;cbn [filter length tally] in *;[lia|].
 destruct (Z.leb_spec (Z.of_nat (length (Meeting b P))) 1);cbn [length];lia.
Qed.

Theorem sparse_cut P A B Q : joined80 P A -> joined80 A B -> joined80 B Q ->
 14<=mass P -> 14<=mass Q ->
 2*(mass B-10)<=lack P B \/ 2*(mass A-10)<=lack A Q.
Proof.
 intros H J K M N. pose proof (sparse_path _ _ _ _ H J K M N).
 pose proof (two_meetings P B);pose proof (two_meetings Q A);rewrite lack_flip;lia.
Qed.
