(** Total multiplicity of width-two projections on the first two charts. *)
Require Export Triangle69.
Import ListNotations. Local Open Scope nat_scope.

Definition twice_visible F g n :=
 filter (fun r=>length (pull g r (seq 0 n))=?2) F.
Definition copies2 F g W t := filter (fun r=>seedb [t] (pull g r W)) F.

Lemma copies2_in F g W t r : In r (copies2 F g W t) <->
 In r F /\ pull g r W=t.
Proof. unfold copies2;rewrite filter_In,seedb_spec;cbn [In];intuition congruence. Qed.

Lemma cap_copies c F g t :
 cells_inside c=true -> In t (two_cells c) ->
 numbered_for (QuadBase.excluded c) F g (seq 0 (QuadBase.prefix c)) (QuadBase.planted c) ->
 length (copies2 F g (seq 0 (QuadBase.prefix c)) t)<=3.
Proof.
 intros I J K. unfold cells_inside in I;rewrite forallb_forall in I;specialize (I t J).
 apply andb_true_iff in I as (N&I);apply existsb_exists in I as (p&P&T).
 apply filter_In in J as (_&L);apply Nat.eqb_eq in L.
 assert (V:valid6 (seq 0 (QuadBase.prefix c)) (QuadBase.planted c) (Cell6 p t)=true).
 { cbn [valid6];rewrite !andb_true_iff,seedb_spec,L;auto. }
 pose proof (PaySix.fee_bound _ _ _ _ _ K V) as D.
 cbn [worth6] in D;rewrite L in D.
 eapply Nat.le_trans;[|exact D];apply NoDup_incl_length;[apply NoDup_filter,simple,K|].
 intros r R;apply copies2_in in R as (R&E).
 apply filter_In;split;auto;cbn [pay6];rewrite E;apply face_spec,equiv;intro x.
 apply containsb_true_iff in T;specialize (T x);rewrite in_inter_iff;tauto.
Qed.

Lemma three_copies F g W t : Regular 4 F -> 3<=length (copies2 F g W t) ->
 triple_cell F (rmap g W) (rmap g t).
Proof.
 intros U H.
 assert (N:NoDup (copies2 F g W t)) by (apply NoDup_filter,simple,U).
 assert (I:forall r, In r (copies2 F g W t) ->
   In r F /\ SetEq (inter r (rmap g W)) (rmap g t)).
 { intros r R;apply copies2_in in R as (R&E);rewrite <-E.
   split;auto;apply equiv;intro x;rewrite in_inter_iff,!in_rmap_iff.
   split.
   - intros [A (i&B&->)];exists i;rewrite ipull;auto.
   - intros (i&A&->);apply ipull in A as (B&A);split;auto;exists i;auto. }
 destruct (copies2 F g W t) as [|a [|b [|d l]]];cbn [length] in H;try lia.
 destruct (I a (or_introl eq_refl)) as (A&P),
          (I b (or_intror (or_introl eq_refl))) as (B&Q),
          (I d (or_intror (or_intror (or_introl eq_refl)))) as (C&R).
 inversion N as [|? ? N1 N2];subst;inversion N2 as [|? ? N3 N4];subst.
 exists a,b,d;repeat (split;[assumption|]);cbn [In] in N1,N3;intuition congruence.
Qed.

Definition cell_list c := nodup (list_eq_dec Nat.eq_dec) (two_cells c).

Theorem two_mass c k F g : ready c -> cells_inside c=true -> triple_limit c k ->
 length F=69 ->
 numbered_for (QuadBase.excluded c) F g (seq 0 (QuadBase.prefix c)) (QuadBase.planted c) ->
 length (twice_visible F g (QuadBase.prefix c)) < 2*length (cell_list c)+k.
Proof.
 intros V I R M K. set (W:=seq 0 (QuadBase.prefix c)).
 set (f:=copies2 F g W). set (high:=fun t=>3<=?length (f t)).
 assert (L:incl (cell_list c) (two_cells c)).
 { intros t A;apply nodup_In in A;auto. }
 assert (D:length (filter high (cell_list c))<k).
 { apply (R _ _ M K);[apply NoDup_filter,NoDup_nodup| |].
   - intros t A;apply filter_In in A;apply L;tauto.
   - intros t A;apply filter_In in A as (_&X);apply three_copies;[apply K|apply Nat.leb_le,X]. }
 assert (B:forall T, incl T (two_cells c) ->
     length (flat_map f T)<=2*length T+length (filter high T)).
 { induction T as [|t T IH];intro J;[cbn;lia|].
   specialize (IH (fun r P=>J r (or_intror P))).
   pose proof (cap_copies _ _ _ _ I (J t (or_introl eq_refl)) K) as X;fold W f in X.
   cbn [flat_map filter length];rewrite app_length.
   destruct (high t) eqn:Y;cbn [length];[lia|apply Nat.leb_gt in Y;lia]. }
 assert (A:incl (twice_visible F g (QuadBase.prefix c)) (flat_map f (cell_list c))).
 { intros r Z;apply filter_In in Z as (P&Q).
   apply in_flat_map;exists (pull g r W);split;[|apply copies2_in;auto].
   apply nodup_In,filter_In;split;auto. unfold W.
   apply (traces_in c F g W [] r V M);[rewrite app_nil_r;exact K|auto]. }
 eapply Nat.le_lt_trans;[exact (NoDup_incl_length (NoDup_filter _ (simple _ (proj1 K))) A)|].
 specialize (B _ L);lia.
Qed.

Theorem two11111 F g : length F=69 ->
 numbered_for [] F g (seq 0 15) seeds11111 -> length (twice_visible F g 15)<=12.
Proof.
 intros M K. pose proof (two_mass base11111 3 F g ready11111
  (eq_refl true <: cells_inside base11111=true) triples11111 M K) as H.
 rewrite (eq_refl 5 <: length (cell_list base11111)=5) in H.
 change (length (twice_visible F g 15)<2*5+3) in H;lia.
Qed.

Theorem two11112 F g : length F=69 ->
 numbered_for one_rep F g (seq 0 14) seeds11112 -> length (twice_visible F g 14)<=7.
Proof.
 intros M K. pose proof (two_mass base11112 2 F g ready11112
  (eq_refl true <: cells_inside base11112=true) triples11112 M K) as H.
 rewrite (eq_refl 3 <: length (cell_list base11112)=3) in H.
 change (length (twice_visible F g 14)<2*3+2) in H;lia.
Qed.
