(** Degree fifteen, now retaining every non-split completion. *)
Require Export Domain15 Keep0 Keep1 Keep2 Keep3 Keep4 Keep5.
Import ListNotations. Local Open Scope nat_scope.
Definition all15:=group0++group1++group2++group3++group4++group5.
Lemma join15 W X : forallb (inspect15 leaves15) W=true -> forallb (inspect15 leaves15) X=true ->
 forallb (inspect15 leaves15) (W++X)=true.
Proof. intros A B. rewrite forallb_app,A,B;auto. Qed.
Local Opaque inspect15.
Lemma searched15 : forallb (inspect15 leaves15) all15=true.
Proof.
 exact (join15 group0 _ retained0 (join15 group1 _ retained1 (join15 group2 _ retained2
    (join15 group3 _ retained3 (join15 group4 group5 retained4 retained5))))).
Qed.
Lemma covered15 : coverage15 all15=true.
Proof. exact (eq_refl true <: coverage15 all15=true). Qed.
Theorem catalogue15 F x : Regular 4 F -> In x (points F) -> length (starF x F)=15 ->
 splitb F x=false -> ~ ~ covers15 (Lx x F) leaves15.
Proof.
 intros U I L E Bad. apply in_points in I as (R&M&X).
 destruct (member_size _ _ U R M) as [T N].
 destruct (strip_info _ _ N X) as [A B].
 destruct (strip x R) as [|b [|c [|d [|w W]]]] eqn:S;try (cbn [length] in B;lia).
 assert (H:Frame R x b c d).
 { split.
   - constructor;auto. rewrite <-S,in_strip;tauto.
   - rewrite <-S. split;intros y J.
     + destruct (Nat.eq_dec x y);[left;auto|right;apply in_strip;split;congruence].
     + destruct J as [<-|J];[auto|apply in_strip in J;tauto]. }
 exact (cover15_with all15 leaves15 searched15 F R x U M L E Bad b c d covered15 H).
Qed.
Print Assumptions catalogue15.
