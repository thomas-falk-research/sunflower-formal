Require Export TenSeeds.
Import ListNotations. Local Open Scope nat_scope.
Definition thin_test K :=
 let G:=fam K in
 if 8<=?length K then
 forallb (fun B=>forallb (fun T=>existsb (fun A=>disjf A T &&
   existsb (fun b=>subsetf (inter A B) [b]) B) G)
   (subs_le (Nat.min 1 (length K-8)) (points G))) G else true.
Lemma thin_table : forallb thin_test catalogue=true.
Proof. exact (eq_refl true <: forallb thin_test catalogue=true). Qed.
Lemma outside_witness F R x B T : Regular 4 F -> In R F -> In x R -> 8<=s F R x ->
 In B (singletons F R x) -> incl T (supp F R x) -> NoDup T -> length T<=Nat.min 1 (s F R x-8) ->
 exists A b, present (singletons F R x) A /\ Disjoint A T /\
 (forall z, In z A -> In z B -> z=b).
Proof.
 intros U I J L H M N W.
 destruct (census_complete _ (apart_PB 2 _ _ (Lx_reg x F U) (link_in _ _ _ I J)))
 as (K&C&(g&h&X&Y&D&E)&Z).
 change (length K=s F R x) in Z.
 assert (P:Tolls.names (singletons F R x) K g h) by (unfold Tolls.names;auto).
 pose proof (proj1 (is_support _ _ _ _ P)) as V.
 pose proof (pull_size g h _ T X (points_NoDup _) N (incl_tran M V)) as Len.
 destruct (D _ H) as (B'&B1&B2). apply in_map_iff in B1 as (S&<-&B1).
 pose proof thin_table as Q;rewrite forallb_forall in Q. specialize (Q _ C).
 unfold thin_test in Q;cbv zeta in Q.
 rewrite (proj2 (Nat.leb_le 8 (length K)) ltac:(lia)),forallb_forall in Q.
 specialize (Q _ B1). rewrite forallb_forall in Q.
 specialize (Q (pull g T (points (fam K))) ltac:(unfold pull;apply filter_in_subs_le;unfold pull in Len;lia)).
 apply existsb_exists in Q as (A&A1&Q);rewrite andb_true_iff,disjf_correct,existsb_exists in Q.
 destruct Q as (Q&b&_&G). apply subsetf_correct in G.
 exists (rmap g A),(g b). split;[apply E,in_map,A1|]. split.
 - intros z K1 K2;apply in_rmap_iff in K1 as (u&T1&->).
   apply (Q _ T1),ipull;split;auto;apply in_points;eauto.
 - intros z K1 K2;apply in_rmap_iff in K1 as (u&T1&->).
   apply (proj1 B2) in K2. rewrite (image g h _ _ X) in K2.
   specialize (G u ltac:(apply in_inter_iff;auto)). destruct G as [->|[]];auto.
Qed.
