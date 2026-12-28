(** The concrete stars from Tests.v pass the separate numerical tests.
    The augmented records with the two local flags cannot coexist. *)
Require Export Matching Tests.
Import ListNotations. Local Open Scope nat_scope.
Definition view_ok F x R :=
 let V:=view F R x in let P:=strip x R in
 forallb (fun A=>forallb (fun B=>negb (disjointb A B)) V) V &&
 forallb (fun a=>forallb (fun b=>
   if negb (a=?b) && occupied_at F R a && occupied_at F R b
   then negb (N.eqb (pigment F R a) (pigment F R b)) else true) P) P.
Definition local_ok F x := forallb (view_ok F x) (starF x F).
Definition record_at F x := (deg F x, value F x, frequency F x, local_ok F x).
Definition one := record_at f15 0.
Definition two := record_at f16 0.
Example record_values :
 one = (15,2883,3,true)%Z /\ two = (16,3284,6,true)%Z.
Proof. vm_compute;split;reflexivity. Qed.
Lemma ok_to_coherent F : Regular 4 F ->
 (forall x, In x (points F) -> local_ok F x=true) ->
 forall R, In R F -> coherent F R.
Proof.
 intros U L R I.
 assert (A:forall x,In x R -> view_ok F x R=true).
 { intros x J. specialize (L x ltac:(apply in_points;exists R;auto)). unfold local_ok in L.
   rewrite forallb_forall in L. apply L,filter_In;split;[auto|apply memb_true_iff;auto]. }
 split.
 - intros x J B C K Q. specialize (A x J). apply andb_true_iff in A as [A _].
   rewrite forallb_forall in A. specialize (A B K). rewrite forallb_forall in A.
   specialize (A C Q). apply negb_true_iff in A. rewrite <- disjointb_correct,A;discriminate.
 - intros x y X Y D E G.
   destruct (ordered_frame _ _ U I) as (a&b&c&d&m&H&_). frame_split H.
   assert (Z:exists z,In z R /\ x<>z /\ y<>z).
   { destruct (Nat.eq_dec x a), (Nat.eq_dec y a), (Nat.eq_dec x b), (Nat.eq_dec y b);
       first [exists a;rewrite inside;intuition congruence|exists b;rewrite inside;intuition congruence|
              exists c;rewrite inside;intuition congruence]. }
   destruct Z as (z&J&V&W). specialize (A z J). apply andb_true_iff in A as [_ A].
   rewrite forallb_forall in A. specialize (A x ltac:(apply in_strip;auto)).
   rewrite forallb_forall in A. specialize (A y ltac:(apply in_strip;auto)).
   rewrite (proj2 (Nat.eqb_neq _ _) D),E,G in A. apply negb_true_iff,A.
Qed.
Definition candidate F := Permutation (map (record_at F) (points F))
 (repeat one 12 ++ repeat two 6).
Theorem reject_assembly F : Regular 4 F -> length F=69 -> ~candidate F.
Proof.
 intros U L P. unfold candidate in P.
 apply (cannot_glue _ U L).
 - apply ok_to_coherent;[auto|]. intros x J.
   assert (X:In (record_at F x) (map (record_at F) (points F))) by (apply in_map,J).
   apply (Permutation_in _ P) in X. apply in_app_iff in X.
   destruct record_values as [V W]. rewrite V,W in X.
   destruct X as [X|X];apply repeat_spec in X;unfold record_at in X;inversion X;auto.
 - pose proof (tsum_perm (fun p=>snd (fst p)) _ _ P) as Q.
   rewrite tally_image in Q. destruct record_values as [V W]. rewrite V,W in Q.
   change (tally (frequency F) (points F) = (12*3+6*6)%Z) in Q. exact Q.
Qed.
Print Assumptions record_values.
Check reject_assembly. Print Assumptions reject_assembly.
