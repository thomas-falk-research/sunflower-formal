(** A singleton contact makes the opposite link intersecting.
    Its transversal number rules out every two-point escape. *)
Require Export WRing Transversals.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Lemma one_contact P A r x :
 joined80 P A -> In r A -> universal78 P x -> In x r ->
 length (inter r (points P))<2 ->
 PB 3 (Lx x P) /\ length (Lx x P)=length P.
Proof.
 intros H R U X L.
 assert (E:starF x P=P).
 { assert (V:forall p, In p P -> memb x p=true) by (intros p T;apply memb_true_iff,U,T).
   clear -V. induction P as [|p P IH];auto. cbn [starF filter]. rewrite (V p (in_eq _ _)).
   f_equal. apply IH. intros;apply V;right;auto. }
 split;[|rewrite Lx_eq,map_length,E;auto].
 assert (J:Regular 3 (Lx x P)) by (apply Lx_reg,(left80 _ _ H)).
 destruct J as (I&D&N);split;auto;split;auto;split;[|auto].
 assert (G:Intersecting (miss (strip x r) (Lx x (P++A)))).
 { apply (apart_inter 2);[apply Lx_reg,H|apply link_in;[apply in_app_iff;auto|exact X]]. }
 assert (Q:incl (Lx x P) (miss (strip x r) (Lx x (P++A)))).
 { intros t T. rewrite Lx_eq,E in T. apply in_map_iff in T as (p&<-&M).
   apply in_DisjointFrom;split.
   + apply link_in;[apply in_app_iff;auto|apply U,M].
   + intros y B C. apply in_strip in B,C.
     assert (Q:In x (points P)) by (apply in_points;exists p;auto).
     assert (K:In y (points P)) by (apply in_points;exists p;tauto).
     assert (V:In x (inter r (points P))) by (apply in_inter_iff;auto).
     assert (W:In y (inter r (points P))) by (apply in_inter_iff;tauto).
     destruct (one79 _ x L V y W) as [<-|[]];tauto. }
 intros a b A1 B1;apply G;apply Q;auto.
Qed.

Lemma contact_side P A : joined80 P A -> 9<=length P -> small_trace77 A P ->
 ~bond77 P A -> side_two A (points P).
Proof.
 intros J M K H r R. pose proof (K _ R).
 destruct (le_lt_dec 2 (length (inter r (points P))));[lia|].
 destruct (single78 _ _ _ J R ltac:(lia) l) as (x&X&U).
 destruct (one_contact _ _ _ _ J R U X l) as (I&L).
 exfalso. apply H. exists x;split;auto.
 intros t T. destruct (in_dec Nat.eq_dec x t) as [Y|Y];auto.
 exfalso.
 assert (G:meets (Lx x P) (inter t (points P))).
 { intros w W D. rewrite Lx_eq in W. apply in_map_iff in W as (p&<-&W).
   apply filter_In in W as [W _].
   destruct (meet_witness p t (proj2 J p t (in_or_app _ _ _ (or_introl W))
     (in_or_app _ _ _ (or_intror T)))) as (y&B&C).
   apply (D y);[apply in_strip;split;auto;congruence|].
   apply in_inter_iff;split;auto;apply in_points;exists p;auto. }
 pose proof (transversal_min _ _ I G) as Z. unfold need in Z.
 rewrite L,(proj2 (Nat.leb_le _ _) M) in Z.
 specialize (K _ T);lia.
Qed.

Lemma touch_nine P A B : joined80 P A -> joined80 A B ->
 9<=length P -> 11<=length B -> 21<=length P+length A ->
 sep77 P B -> side_two A (points P).
Proof.
 intros H J P1 B1 L D. apply contact_side;auto.
 - apply (cut_trace77 _ _ _ J B1),sep_rev77,D.
 - apply no_big_bond77;auto.
Qed.

Theorem no_path_nine P A B Q :
 joined80 P A -> joined80 A B -> joined80 B Q ->
 9<=length P -> 12<=length A -> 12<=length B -> 9<=length Q ->
 sep77 P B -> sep77 Q A -> False.
Proof.
 intros H J K P1 A1 B1 Q1 D E.
 apply (clash78 _ _ J).
 - exists B;split;[apply self79,(left80 _ _ K)|split;[unfold mass,row;lia|]].
   intros r R. destruct (member_size _ _ (left80 _ _ J) _ R) as [L N].
   apply (free_upper78 P _ _ L N D).
   rewrite (touch_nine _ _ _ H J P1 ltac:(lia) ltac:(lia) D r R);lia.
 - exists A;split;[apply self79,(left80 _ _ J)|split;[unfold mass,row;lia|]].
   intros r R. destruct (member_size _ _ (left80 _ _ K) _ R) as [L N].
   apply (free_upper78 Q _ _ L N E).
   rewrite (touch_nine _ _ _ (rev80 _ _ K) (rev80 _ _ J) Q1 ltac:(lia) ltac:(lia) E r R);lia.
Qed.
