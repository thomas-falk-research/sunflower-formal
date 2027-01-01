(** Charge covers against the two singleton cells. A row of the
    covered subfamily must avoid both attachment points. *)
Require Export Residual49.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Definition due49 F R a b t :=
 rate23 t - length (filter (containsb t) (cell F R [a])) -
            length (filter (containsb t) (cell F R [b])).
Definition cost_pair49 F R a b C := fold_right Nat.add 0 (map (due49 F R a b) C).
Definition paid_pair49 F R a b L n :=
 exists C, cost_pair49 F R a b C<=n /\
 (forall t,In t C -> NoDup t /\ 1<=length t<=4) /\
 (forall W,In W L -> exists t,In t C /\ Subset t W).

Section Paid.
Variables (F:Family) (R:row) (a b:nat) (L:Family).
Hypotheses (U:Regular 4 F) (A:In a R) (B:In b R) (AB:a<>b)
 (D:NoDup L) (H:incl L (rest49 F a b)).

Lemma paid_one49 t : NoDup t -> 1<=length t<=4 ->
 length (filter (containsb t) L)<=due49 F R a b t.
Proof.
 intros N G. set (M:=cell F R [a]++cell F R [b]++L).
 assert (P:NoDup M).
 { unfold M. apply NoDup_app_disjoint.
   - apply NoDup_filter,simple,U.
   - apply NoDup_app_disjoint;[apply NoDup_filter,simple,U|auto|].
     intros X I J. apply H,in_rest49 in J as (_&_&K).
     apply K;exact (proj1 (proj2 (single_row49 _ _ _ _ B I))).
   - intros X I J. destruct (single_row49 _ _ _ _ A I) as (_&Y&Z&_).
     apply in_app_iff in J as [J|J].
     + apply AB;apply (proj1 (proj2 (proj2 (single_row49 _ _ _ _ B J))));auto.
     + apply H,in_rest49 in J;tauto. }
 assert (W:incl M F).
 { intros X I. unfold M in I;rewrite !in_app_iff in I;destruct I as [I|[I|I]].
   - apply filter_In in I;tauto.
   - apply filter_In in I;tauto.
   - apply H,in_rest49 in I;tauto. }
 pose proof (budget23 M t (reg_sub _ _ _ U P W) N G) as Y.
 unfold M in Y;rewrite !filter_app,!app_length in Y. unfold due49;lia.
Qed.

Theorem paid_bound49 n : paid_pair49 F R a b L n -> length L<=n.
Proof.
 intros (C&V&N&X).
 set (bucket:=fun t=>filter (containsb t) L).
 assert (I:incl L (flat_map bucket C)).
 { intros W J. destruct (X _ J) as (t&K&T).
   apply in_flat_map;exists t;split;auto;apply filter_In;split;auto;apply containsb_true_iff,T. }
 eapply Nat.le_trans;[|exact V]. eapply Nat.le_trans;[apply (NoDup_incl_length D I)|].
 clear V X I. induction C as [|t C IH];[reflexivity|].
 destruct (N _ (in_eq _ _)) as (Nt&Lt). pose proof (paid_one49 t Nt Lt).
 specialize (IH (fun z J=>N z (in_cons _ _ _ J))).
 cbn [flat_map];rewrite app_length. unfold bucket,cost_pair49 in *;cbn [fold_right map];lia.
Qed.
End Paid.

Lemma meet_rest49 F R a b c d : Frame R a b c d ->
 length (Meeting R (rest49 F a b))=s F R c+s F R d+pair F R c d.
Proof.
 intro H. pose proof (rest_partition49 _ _ _ _ _ H F) as K.
 pose proof (meeting_disjoint_partition R (rest49 F a b)) as P.
 assert (E:miss R (rest49 F a b)=miss R F).
 { destruct (frame_facts _ _ _ _ _ H) as (_&_&_&_&_&_&Y).
   unfold miss,DisjointFrom,rest49;clear K P;induction F as [|W F IH];auto.
   cbn [filter]. destruct (negb (memb a W||memb b W)) eqn:D.
   - cbn [filter];rewrite IH;auto.
   - destruct (disjointb R W) eqn:T;auto. exfalso.
     apply disjointb_correct in T. apply negb_false_iff,orb_true_iff in D.
     destruct D as [D|D];apply memb_true_iff in D;[apply (T a)|apply (T b)];auto;apply Y;auto. }
 unfold miss in *;rewrite E in P;lia.
Qed.

Definition exhausted49 F R a b S :=
 let V:=rest49 F a b in
 paid_pair49 F R a b V 39 \/
 paid_pair49 F R a b (Meeting R V) (pair_need49 (s F R a) (s F R b)-1) \/
 (paid_pair49 F R a b (Meeting S V) 2 /\
  (forall W,In W V -> ~Disjoint S W -> length (inter W S)=3)).
Theorem obstruction49 F R a b c d S :
 Regular 4 F -> In R F -> Frame R a b c d ->
 9<=s F R a -> 6<=s F R c ->
 pair_need49 (s F R a) (s F R b)<=s F R c+s F R d+pair F R c d ->
 26<=length (miss R F) -> 40<=length (rest49 F a b) ->
 incl (supp F R a) S -> Disjoint R S -> ~exhausted49 F R a b S.
Proof.
 intros U I H T L Y K N J Z E.
 destruct (frame_facts _ _ _ _ _ H) as (AB&_&_&_&_&_&P).
 assert (A:In a R) by (apply P;auto). assert (B:In b R) by (apply P;auto).
 pose proof (NoDup_filter (fun W=>negb (memb a W||memb b W)) (simple _ U)) as D.
 fold (rest49 F a b) in D.
 assert (V:forall X n,paid_pair49 F R a b (Meeting X (rest49 F a b)) n ->
   length (Meeting X (rest49 F a b))<=n).
 { intros X n;apply paid_bound49;auto.
   - apply NoDup_filter;auto.
   - intros w W;apply filter_In in W;tauto. }
 destruct E as [E|[E|[E G]]].
 - pose proof (paid_bound49 _ _ _ _ _ U A B AB D (incl_refl _) _ E);lia.
 - specialize (V _ _ E);rewrite (meet_rest49 _ _ _ _ _ _ H) in V.
   unfold pair_need49 in *;repeat destruct (_=?_);lia.
 - pose proof (rare_trace49 _ _ _ _ _ _ _ U I H L A T J (V _ _ E) G Z);lia.
Qed.
