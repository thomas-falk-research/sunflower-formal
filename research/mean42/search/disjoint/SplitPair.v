Require Export Choice7.
Import ListNotations. Local Open Scope nat_scope.
Definition split_at (G:Family) v t w :=
 existsb (fun r=>memb v r && xorb (memb t r) (memb w r)) G.
Definition split_entry K :=
 if 9<=?length K then
 let G:=fam K in let X:=points G in
 forallb (fun v=>forallb (fun t=>forallb (fun w=>
 (v=?t)||(v=?w)||(t=?w)||split_at G v t w) X) X) X
 else true.
Lemma split_table : forallb split_entry catalogue=true.
Proof. exact (eq_refl true <: forallb split_entry catalogue=true). Qed.
Local Opaque catalogue.
Lemma split_design F b x v t w : large F b x -> In v (supp F b x) ->
 In t (supp F b x) -> In w (supp F b x) -> v<>t -> v<>w -> t<>w ->
 exists r,present (singletons F b x) r /\ In v r /\ (~In t r \/ ~In w r) /\ (In t r \/ In w r).
Proof.
 intros H V T W VT VW TW.
 destruct (typed _ _ _ H) as (K&g&h&I&E&L).
 pose proof (proj1 (is_support _ _ _ _ E)) as M.
 apply M in V,T,W. apply in_rmap_iff in V as (i&V&->),T as (j&T&->),W as (k&W&->).
 pose proof split_table as P. rewrite forallb_forall in P;specialize (P _ I).
 unfold split_entry in P. assert (G:(9<=?length K)=true) by (apply Nat.leb_le;rewrite L;apply H).
 rewrite G in P. cbv zeta in P. rewrite forallb_forall in P;specialize (P _ V).
 rewrite forallb_forall in P;specialize (P _ T). rewrite forallb_forall in P;specialize (P _ W).
 rewrite !orb_true_iff,!Nat.eqb_eq in P.
 assert (Q:split_at (fam K) i j k=true) by (intuition congruence).
 apply existsb_exists in Q as (r&J&X).
 rewrite andb_true_iff,memb_true_iff in X.
 destruct E as (A&B&C&D). exists (rmap g r). split.
 - apply D,in_map,J.
 - rewrite !(image g h _ _ A), <- (memb_true_iff j r), <- (memb_true_iff k r).
   clear -X;destruct (memb j r),(memb k r);simpl in X;intuition congruence.
Qed.
