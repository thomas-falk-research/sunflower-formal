(** Any single member can serve as a witness for a cover of just a
    portion of the traces. Known neighbors outside the test family
    reduce the remaining disjointness budget. *)
Require Export Eighty.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Lemma partial_cover34 F V D X S : Regular 4 F -> In X F ->
 NoDup V -> incl V F -> NoDup D -> incl D F ->
 (forall W,In W D -> ~In W V) -> (forall W,In W D -> Disjoint X W) ->
 (forall W,In W V -> Disjoint S W -> Disjoint X W) ->
 length V+length D<=34+length (Meeting S V).
Proof.
 intros U I N A M B L E H.
 assert (P:incl (miss S V++D) (miss X F)).
 { intros W J. apply in_app_iff in J as [J|J];apply in_DisjointFrom.
   - apply in_DisjointFrom in J as [V1 K];auto.
   - auto. }
 assert (Q:NoDup (miss S V++D)).
 { apply NoDup_app_disjoint;[apply NoDup_filter,N|auto|].
   intros W J K;apply (L _ K);apply in_DisjointFrom in J;tauto. }
 pose proof (NoDup_incl_length Q P) as T. rewrite app_length in T.
 pose proof (disjoint_cap34 _ _ U I).
 pose proof (meeting_disjoint_partition S V). unfold num,miss in *;lia.
Qed.

Definition avoiding34 F a b := filter (fun W=>negb (memb a W||memb b W)) F.
Lemma avoiding_in34 F a b W : In W (avoiding34 F a b) <->
 In W F /\ ~In a W /\ ~In b W.
Proof.
 unfold avoiding34;rewrite filter_In,negb_true_iff,orb_false_iff,!memb_false_iff;tauto.
Qed.

Theorem two_group34 F a b X S D : Regular 4 F -> In X F ->
 (forall t,In t X -> t=a \/ In t S) -> NoDup D -> incl D F ->
 (forall W,In W D -> In b W /\ Disjoint X W) ->
 length (avoiding34 F a b)+length D<=34+length (Meeting S (avoiding34 F a b)).
Proof.
 intros U I T N L H.
 apply (partial_cover34 F _ _ X _ U I);auto.
 - apply NoDup_filter,simple,U.
 - intros W J;apply avoiding_in34 in J;tauto.
 - intros W J K;apply avoiding_in34 in K;specialize (H _ J);tauto.
 - intros W J;apply H,J.
 - intros W J K t Y Z. apply avoiding_in34 in J.
   destruct (T t Y) as [->|R];[tauto|exact (K t R Z)].
Qed.

Corollary few_traces34 F a b X S : Regular 4 F -> In X F ->
 (forall t,In t X -> t=a \/ In t S) ->
 length (Meeting S (avoiding34 F a b))<=3 -> length (avoiding34 F a b)<=37.
Proof.
 intros U I H E.
 pose proof (two_group34 _ _ b _ _ [] U I H (NoDup_nil _) (incl_nil_l _) ltac:(contradiction));lia.
Qed.
