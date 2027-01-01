(** Rigidity at nine rows per class. For the triple A,C,F the support
    used by A to meet F is forced inside C, where D cannot reach it. *)
Require Export NineContact.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Lemma no_join_star A B T :
 joined80 A (B++T) -> 9<=length A -> 9<=length B -> 3<=length T ->
 ~bond77 A B.
Proof.
 intros [U I] X Y Z (x&H&K).
 assert (L:In x (points (A++B++T))).
 { destruct A as [|a A];[simpl in X;lia|].
   apply in_points;exists a;split;[left;auto|apply H;left;auto]. }
 pose proof (intersecting_cap17 _ U I ltac:(rewrite !app_length;lia) _ L) as D.
 assert (M:incl (A++B) (starF x (A++B++T))).
 { intros r R. apply filter_In. apply in_app_iff in R as [R|R];
    rewrite !in_app_iff,memb_true_iff;auto. }
 assert (N:NoDup (A++B)) by
  (apply (NoDup_app_remove_r _ T);rewrite <-app_assoc;apply simple,U).
 pose proof (NoDup_incl_length N M) as Q. rewrite app_length in Q.
 unfold deg,mass in D;lia.
Qed.

Lemma side_inter9 A P S : side_two A (points P) ->
 (forall t,In t S <-> In t (points A) /\ In t (points P)) ->
 side_two A S.
Proof.
 intros H G r R.
 assert (Q:inter r S=inter r (points P)).
 { unfold inter. apply filter_ext_in. intros t T.
   assert (Y:In t (points A)) by (apply in_points;exists r;auto).
   destruct (in_dec_nat t S),(in_dec_nat t (points P));auto;specialize (G t);tauto. }
 rewrite Q;apply H,R.
Qed.

Lemma through_middle9 A C F G :
 Regular 4 A -> side_two A (points C) -> side_two A (points G) ->
 sep77 G C -> sep77 G F ->
 forall t,In t (points A) -> In t (points F) -> In t (points C).
Proof.
 intros U X Y D E t I J. apply in_points in I as (a&R&K).
 destruct (member_size _ _ U _ R) as [L N].
 assert (V:NoDup (inter a (points C)++inter a (points G))).
 { apply cat_nodup;auto using inter_NoDup. intros v H Q;apply in_inter_iff in H,Q;apply (D v);tauto. }
 assert (P:incl a (inter a (points C)++inter a (points G))).
 { apply NoDup_length_incl;auto.
   - rewrite app_length,(X a R),(Y a R);lia.
   - apply incl_app;apply inter_Subset_l. }
 specialize (P t K);rewrite in_app_iff,!in_inter_iff in P. assert (~In t (points G)) by (intro M;exact (E _ M J));tauto.
Qed.

Lemma bridge_upper9 A C F D H :
 joined80 F D -> joined80 F H -> D<>[] -> H<>[] ->
 sep77 D H -> sep77 D C -> sep77 H A ->
 (forall t, In t (points A) -> In t (points F) -> In t (points C)) ->
 small_trace77 F A.
Proof.
 intros X Y ND NH DH DC HA V r R.
 destruct D as [|d D],H as [|h H];try contradiction.
 destruct (meet_witness r d (proj2 X r d (in_or_app _ _ _ (or_introl R))
    (in_or_app _ _ _ (or_intror (in_eq _ _))))) as (i&I&K).
 destruct (meet_witness r h (proj2 Y r h (in_or_app _ _ _ (or_introl R))
    (in_or_app _ _ _ (or_intror (in_eq _ _))))) as (j&J&L).
 assert (S:In i (points (d::D))) by (apply in_points;exists d;auto using in_eq).
 assert (T:In j (points (h::H))) by (apply in_points;exists h;auto using in_eq).
 assert (O:~In i (points A)) by
  (intro P;apply (DC _ S),V;auto;apply in_points;exists r;auto).
 assert (P:~In j (points A)) by (exact (HA j T)).
 assert (Z:i<>j) by (intro E;subst j;exact (DH i S T)).
 destruct (member_size _ _ (left80 _ _ X) _ R) as [M N].
 assert (W:NoDup (i::j::inter r (points A))).
 { constructor;[intros [E|E];[congruence|apply in_inter_iff in E;tauto]|].
   constructor;[intro E;apply in_inter_iff in E;tauto|apply inter_NoDup,N]. }
 assert (Q:incl (i::j::inter r (points A)) r).
 { intros x [<-|[<-|U]];auto;apply in_inter_iff in U;tauto. }
 pose proof (NoDup_incl_length W Q);cbn [length] in *;lia.
Qed.

Theorem no_nine_ring A B C D E F G H :
 bands77 A B C D E F G H ->
 9<=length A -> 9<=length C -> 9<=length F -> 9<=length G ->
 11<=length E+length H -> 3<=length D -> False.
Proof.
 intros J LA LC LF LG EH LD. unfold_bands77 J.
 assert (K:joined80 A G) by (apply rev80,(part_join77 _ _ _ gad)).
 assert (P:joined80 A C) by (apply (part_join77 _ _ _ acf)).
 assert (Q:joined80 F A) by (apply (part_join77 _ _ _ fad)).
 assert (AG:side_two A (points G)).
 { apply (contact_side _ _ (rev80 _ _ K) LG).
   - apply (cut_trace77 _ _ _ acf);[rewrite app_length;lia|].
     apply sep_rev77,sep_cat77;auto.
   - apply (no_join_star _ _ _ gad LG LA).
     exact LD. }
 assert (AC:side_two A (points C)).
 { apply (contact_side _ _ (rev80 _ _ P) LC).
   - apply (cut_trace77 _ _ _ adg);[rewrite app_length;lia|].
     apply sep_rev77,sep_cat77;auto.
   - intros (x&I&T);apply (no_join_star _ _ _ acf LA LC ltac:(lia));exists x;auto. }
 assert (CA:side_two C (points A)).
 { apply (contact_side _ _ P LA).
   - apply (cut_trace77 _ _ _ ceh);[rewrite app_length;lia|].
     apply sep_rev77,sep_cat77;auto.
   - apply (no_join_star _ _ _ acf LA LC);lia. }
 assert (FA:side_two F (points A)).
 { apply (contact_side _ _ (rev80 _ _ Q) LA).
   - apply (bridge_upper9 _ C _ D H (rev80 _ _ (part_join77 _ _ _ dfa))
       (part_join77 _ _ _ fhc) nd nh dh dc ha).
     apply (through_middle9 _ _ _ G (left80 _ _ acf) AC AG gc gf).
   - intros (x&I&T);apply (no_join_star _ _ _ fad LF LA LD);exists x;auto. }
 set (S:=inter (points A) (points (C++F))).
 assert (V:forall t, In t S <-> In t (points A) /\ In t (points (C++F))) by
  (intro;apply in_inter_iff).
 assert (Y:side_two A S).
 { apply (exact_side78 _ _ _ acf);[unfold mass,row;rewrite app_length;lia| |exact V].
   intros r R. destruct (member_size _ _ (left80 _ _ acf) _ R) as [M N].
   apply (free_upper78 G _ _ M N (sep_cat77 _ _ _ gc gf));rewrite (AG _ R);lia. }
 assert (Z:side_two (C++F) S).
 { apply (side_inter9 _ A);[|intro t;rewrite V;tauto].
   intros r R;apply in_app_iff in R as [R|R];auto. }
 pose proof (shared_support_cap _ _ _ acf Y Z ltac:(apply inter_NoDup,points_NoDup) V) as W.
 rewrite app_length in W;lia.
Qed.
