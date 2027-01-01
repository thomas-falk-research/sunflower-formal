Require Export MapTickets49.
From Sunflower Require Import CensusGen IotaRate.
Import ListNotations. Local Open Scope nat_scope.
Definition points_pair49 t := six49++filter (fun x=>6<=?x) (map (fresh49 t) six49).
Definition lhs49 i := map mask49 (design_pair49 i).
Definition rhs49 j t := images49 (fresh49 t) (design_pair49 j).
Definition target49 i j k :=
 match k with
 | All49=>40 | Short49=>if i:bool then 14 else if j:bool then 15 else 18
 | Rare49=>3 end.
Definition linked49 F R a b i j t f :=
 let L:=points_pair49 t in
 coords49 R f L /\ represents49 F R a f L (lhs49 i) /\
 represents49 F R b f L (rhs49 j t) /\ incl (supp F R a) (rmap f L).
Lemma execute49 F R a b i j t k C f : Regular 4 F -> In a R -> In b R -> a<>b ->
 linked49 F R a b i j t f ->
 target49 i j Short49=pair_need49 (s F R a) (s F R b) ->
 check_plan49 i j (t,k,C)=true ->
 exhausted49 F R a b (rmap f (points_pair49 t)).
Proof.
 intros U A B E (J&G&H&_) S V.
 set (L:=points_pair49 t) in *.
 change (masks_ok49 L C &&
   (fold_right Nat.add 0 (map (pay_pair49 (lhs49 i) (rhs49 j t)) C) <? target49 i j k)
   && witness_test49 (lhs49 i) (rhs49 j t) k C L=true) in V.
 rewrite !andb_true_iff,Nat.ltb_lt in V;destruct V as ((M&N)&K).
 pose proof (apply_paid49 _ _ _ _ _ _ _ _ _ _ U A B E J G H K) as P.
 pose proof (concrete49 _ _ _ _ _ _ _ _ _ _ U A B E J G H K) as Y.
 destruct J as (Q&D&I&W).
 destruct k.
 - left. apply P;[assumption|cbn [target49] in N;lia|apply incl_refl|auto].
 - right;left. rewrite S in N. apply P;[assumption|lia| |].
   + intros X X1;apply filter_In in X1;tauto.
   + intros X X1;apply in_Meeting in X1 as (X1&X2).
     apply in_rest49 in X1 as (X1&_). apply Nat.leb_le,(full_project49 _ _ _ R);auto.
     exact (proj1 (member_size _ _ U _ X1)).
 - right;right;split.
   + apply P;[assumption|cbn [target49] in N;lia| |].
     * intros X X1;apply filter_In in X1;tauto.
     * intros X X1;apply in_Meeting in X1 as (_&X2);apply meets_project49,X2.
   + intros X X1 X2. specialize (Y _ X1 (meets_project49 _ _ _ X2)).
     unfold enough49 in Y;apply andb_true_iff in Y as (V&_).
     apply Nat.eqb_eq in V. rewrite (projected_size49 _ _ _ Q D I) in V.
     rewrite <-V. apply same_len.
     * apply in_rest49 in X1 as (X1&_). apply NoDup_filter;exact (proj2 (member_size _ _ U _ X1)).
     * apply NoDup_filter;apply (local_nd49 _ _ Q _ (incl_refl _)),D.
     * intro x;rewrite !in_inter_iff;tauto.
Qed.
