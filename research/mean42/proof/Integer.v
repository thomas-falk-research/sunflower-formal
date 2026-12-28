(** A dynamic programming certificate checks every size and every possible
    next point. r=1 reserves one incidence per point and subtracts 5 per
    incidence. The d=1 transition has zero cost and zero reward. *)
Require Export Spectrum Tables.
Import ListNotations. Local Open Scope Z_scope.
Definition col (t:list Z) n := nth n t 0.
Definition ok (t:list Z) (b r n:nat) :=
 (0<=?col t n) && forallb (fun d=>
   (n <? d-r)%nat || (ceiling d-5*Z.of_nat r*Z.of_nat d + col t (n-(d-r)) <=? col t n))
     (seq 1 b).
Definition certified_table (t:list Z) (b r n:nat) target :=
 (col t n <=? target) && forallb (ok t b r) (seq 0 (S n)).
Lemma pack F (t:list Z) b r n P :
 Regular 4 F -> capped F (Z.of_nat b) -> (r<=1)%nat ->
 incl P (points F) ->
 tally (deg F) P-Z.of_nat r*mass P<=Z.of_nat n ->
 forallb (ok t b r) (seq 0 (S n))=true ->
 tally (value F) P-5*Z.of_nat r*tally (deg F) P<=col t n.
Proof.
 intros U M R. revert n. induction P as [|x X IH];intros n J L C.
 - rewrite forallb_forall in C. specialize (C n ltac:(apply in_seq;lia)).
   apply andb_true_iff in C as [C _]. apply Z.leb_le in C. cbn [tally]. lia.
 - set (d:=length (starF x F)). specialize (IH (n-(d-r))%nat (fun a I=>J _ (or_intror I))).
   assert (JX:incl X (points F)) by (intros a I;apply J;right;auto). specialize (J x (in_eq _ _)).
   assert (E:deg F x=Z.of_nat d) by reflexivity.
   assert (B:(1<=d<=b)%nat).
   { pose proof (M _ J). pose proof (positive_degree F x J). unfold d,deg,mass in *;lia. }
   assert (Y:0<=tally (deg F) X-Z.of_nat r*mass X).
   { assert (A:forall P,incl P (points F) -> mass P <= tally (deg F) P).
     { induction P as [|z P IP];intro I;[reflexivity|].
       specialize (IP (fun a Ia=>I a (or_intror Ia))). specialize (I z (in_eq _ _)).
       pose proof (positive_degree F z I). unfold deg,mass in *. cbn [length tally]. lia. }
     specialize (A X JX).
     unfold mass in *. nia. }
   assert (D:mass (x::X)=1+mass X) by (unfold mass;cbn [length];lia).
   cbn [tally] in L. rewrite D,E in L.
   specialize (IH ltac:(lia)). rewrite forallb_forall in C.
   specialize (IH ltac:(rewrite forallb_forall;intros i G;apply C;apply in_seq in G;apply in_seq;lia)).
   specialize (C n ltac:(apply in_seq;lia)). apply andb_true_iff in C as [_ C].
   rewrite forallb_forall in C. specialize (C d ltac:(apply in_seq;lia)).
   apply orb_true_iff in C as [C|C];[apply Nat.ltb_lt in C;lia|apply Z.leb_le in C].
   pose proof (value_bound F x U J) as V. fold d in V. cbn [tally]. rewrite E. lia.
Qed.
Theorem table_bound F t b r n target :
 Regular 4 F -> length F=69%nat -> capped F (Z.of_nat b) ->
 (r<=1)%nat -> 276-Z.of_nat r*mass (points F)<=Z.of_nat n ->
 certified_table t b r n target=true ->
 18*total_meetings F+138 <= target + 1380*Z.of_nat r.
Proof.
 intros U L M R A H. apply andb_true_iff in H as [B H]. apply Z.leb_le in B.
 pose proof (incidence_budget 4 F U) as D. pose proof (total_value _ U) as G.
 assert (J:mass F=69) by (unfold mass;rewrite L;auto).
 pose proof (pack _ t b r n _ U M R (incl_refl _) ltac:(rewrite D,J;lia) H) as W.
 rewrite D,J in W. lia.
Qed.
Lemma odd_total F : Regular 4 F -> length F=69%nat ->
 exists p,total_meetings F=4761-2*p.
Proof.
 intros U L. destruct (twice _ U) as (p&E). exists p. unfold total_meetings,Parity.ordered in *.
 pose proof (partition_sum F F) as H. unfold mass in *. rewrite L in H. lia.
Qed.
Print Assumptions table_bound.
