(** A family of intersecting triples of size six or larger imposes
    a small transversal budget on any regular family of four-sets. *)
Require Export Exterior Design Spectrum.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Definition rate23 t := match length (t:row) with 1=>20|2=>6|3=>2|4=>1|_=>0 end.
Definition cost23 L := fold_right Nat.add 0 (map rate23 L).
Definition minimal23 C := filter (fun t=>negb (existsb (fun r=>
  (length (r:row) <? length t) && containsb r t) C)) C.
Definition cover23 K := minimal23 (covers_in (fam K) [] 4).
Definition test23 K :=
 if 6<=?length K then
 let L:=cover23 K in
 (cost23 L<=?length K+23) &&
 forallb (fun r=>cg_nodupb r && (1<=?length r) && (length r<=?4)) L &&
 forallb (fun t=>existsb (fun r=>containsb r t) L) (covers_in (fam K) [] 4)
 else true.
Lemma table23 : forallb test23 catalogue=true.
Proof. vm_compute;reflexivity. Qed.

Lemma through_four23 F p : Regular 4 F -> NoDup p -> length p=4 ->
 length (filter (containsb p) F)<=1.
Proof.
 intros U N D. assert (H:forall r,In r (filter (containsb p) F) -> In r F /\ SetEq p r).
 { intros r R;apply filter_In in R as [R K];split;auto.
   apply Subset_eq_length_SetEq;auto;[apply containsb_true_iff,K|].
   rewrite D,(proj1 (member_size _ _ U _ R));auto. }
 pose proof (NoDup_filter (containsb p) (simple _ U)) as T.
 destruct (filter (containsb p) F) as [|a [|b l]];simpl;try lia.
 destruct (H a ltac:(left;auto)) as (A&I),(H b ltac:(right;left;auto)) as (B&J).
 assert (E:a=b) by (apply (@SetNoDup_setEq_eq F a b);[apply U|auto|auto|eapply SetEq_trans;[apply SetEq_sym,I|exact J]]).
 subst;inversion T as [|? ? R T1];subst;exfalso;apply R;left;auto.
Qed.
Lemma budget23 F t : Regular 4 F -> NoDup t -> 1<=length t<=4 ->
 length (filter (containsb t) F)<=rate23 t.
Proof.
 intros U N L.
 destruct (length t) as [|[|[|[|[|n]]]]] eqn:E;try lia;unfold rate23;rewrite E.
 - destruct t as [|x [|y l]];try discriminate.
   change (length (filter (fun u=>memb x u && true) F)<=20).
   assert (A:length (starF x F)<=20).
   { destruct (in_dec Nat.eq_dec x (points F)) as [R|R].
     - pose proof (all_degrees F U _ R);unfold Energy.deg,mass in *;lia.
     - destruct (starF x F) as [|a l] eqn:H;[simpl;lia|].
       assert (V:In a (starF x F)) by (rewrite H;left;auto).
       apply filter_In in V as (V&B);apply memb_true_iff in B;exfalso;apply R,in_points;exists a;auto. }
   erewrite filter_ext;[exact A|intros;rewrite andb_true_r;auto].
 - destruct t as [|x [|y [|z l]]];try discriminate.
   eapply (both_points _ x y);[apply reg_filter,U|inversion N as [|? ? P Q];subst;intro J;apply P;simpl;auto|].
   intros A I. apply filter_In in I as [_ B];apply containsb_true_iff in B.
   split;apply B;simpl;auto.
 - exact (@top_link_degree_at_most_two 4 F t ltac:(lia) (proj1 U)
     (proj1 (proj2 U)) N E (proj2 (proj2 U))).
 - apply through_four23;auto.
Qed.

Lemma pay_cover23 F g h C : Regular 4 F -> (forall x:nat,h (g x)=x) ->
 (forall t,In t C -> NoDup t /\ 1<=length t<=4) ->
 (forall B,In B F -> exists t,In t C /\ Subset (rmap g t) B) ->
 length F<=cost23 C.
Proof.
 intros U I V H. set (bucket:=fun t=>filter (containsb (rmap g t)) F).
 assert (G:incl F (flat_map bucket C)).
 { intros B M. destruct (H B M) as (t&Y&T).
   apply in_flat_map;exists t;split;auto;apply filter_In;split;auto;apply containsb_true_iff,T. }
 eapply Nat.le_trans;[eapply NoDup_incl_length;[apply simple,U|exact G]|].
 clear H G. induction C as [|t C IH];[reflexivity|].
 destruct (V _ (in_eq _ _)) as (N&L).
 pose proof (budget23 _ _ U (rmap_NoDup _ _ I _ N)
   ltac:(unfold rmap;rewrite map_length;exact L)) as Q.
 specialize (IH (fun u W=>V u (in_cons _ _ _ W))).
 cbn [flat_map];rewrite app_length. unfold cost23 in *;cbn [map fold_right].
 unfold rate23 in Q at 1;unfold rmap in Q;rewrite map_length in Q.
 unfold bucket,rate23,rmap in *;lia.
Qed.

Theorem transversal23 F G : Regular 4 F -> PB 3 G -> 6<=length G ->
 (forall W,In W F -> meets G W) -> length F<=length G+23.
Proof.
 intros U V L H.
 destruct (census_complete G V) as (K&I&(g&h&E)&N).
 assert (P:Tolls.names G K g h) by exact E.
 pose proof table23 as T;rewrite forallb_forall in T;specialize (T _ I).
 unfold test23 in T. destruct (6<=?length K) eqn:Z;[|apply Nat.leb_gt in Z;lia].
 rewrite !andb_true_iff,Nat.leb_le,!forallb_forall in T.
 destruct T as ((D&A)&B). rewrite N in D. eapply Nat.le_trans;[|exact D].
 apply (pay_cover23 _ g h _ U (proj1 P)).
 - intros t J;specialize (A _ J).
   rewrite !andb_true_iff,!Nat.leb_le in A;destruct A as ((Y&Q)&X).
   split;[apply nodupb_NoDup,Y|lia].
 - intros W J. destruct (named_cut _ _ _ _ _ P (H W J)) as (M&Y&_&S).
   pose proof (NoDup_incl_length M Y) as R.
   unfold rmap in R;rewrite map_length,(proj1 (member_size _ _ U _ J)) in R.
   assert (Q:In (cut K h W) (covers_in (fam K) [] 4)).
   { apply filter_In;split;[apply filter_in_subs_le,R|].
     apply andb_true_iff;split;[apply disjf_correct;intros x []|].
     apply forallb_forall;intros t J1;apply negb_true_iff,Bool.not_true_iff_false;rewrite disjf_correct;auto. }
   specialize (B _ Q). apply existsb_exists in B as (t&X&A1).
   apply containsb_true_iff in A1. exists t;split;auto.
   intros y J1;apply in_rmap_iff in J1 as (x&J1&->);apply Y,in_map,A1,J1.
Qed.
