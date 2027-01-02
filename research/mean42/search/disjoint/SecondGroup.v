(** A row through b and one more root point, avoiding a, costs an
    additional disjoint neighbor for a suitable singleton at a. *)
Require Export PriceAt69.
Require Import Spectrum.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Lemma extra_row37 F R a b :
 Regular 4 F -> In R F -> In a R -> In b R -> 69<=length F ->
 length (rest49 F a b)<=37 ->
 exists W,In W F /\ In b W /\ ~In a W /\ length (setminus W R)<=2.
Proof.
 intros U I A B L V.
 set (Y:=starF a F++cell F R [b]++rest49 F a b).
 destruct (split_list F (fun W=>~In W Y)) as [D|D].
 - intros W _;destruct (in_dec (list_eq_dec Nat.eq_dec) W Y);auto.
 - destruct D as (W&J&N). unfold Y in N;rewrite !in_app_iff,in_rest49 in N.
   assert (X:~In a W) by (intro X;apply N;left;apply filter_In;rewrite memb_true_iff;auto).
   assert (T:In b W) by (destruct (in_dec_nat b W);tauto).
   exists W;repeat split;auto.
   pose proof (split_len W R). pose proof (proj1 (member_size _ _ U W J)).
   destruct (le_dec (length (setminus W R)) 2);auto.
   exfalso;apply N;right;left. apply filter_In;split;auto;apply face_spec.
   apply equiv;intro x. rewrite in_inter_iff.
   assert (D:In b (inter W R)) by (apply in_inter_iff;auto).
   split.
   + intros [R1 W1]. pose proof (one79 (inter W R) b ltac:(lia) D x ltac:(apply in_inter_iff;auto)).
     assumption.
   + intros [<-|[]];auto.
 - exfalso. assert (P:incl F Y) by (intros w W;destruct (in_dec (list_eq_dec Nat.eq_dec) w Y);auto;exfalso;apply (D _ W);auto).
   pose proof (NoDup_incl_length (simple _ U) P) as K. unfold Y in K;rewrite !app_length in K.
   pose proof (all_degrees _ U a ltac:(apply in_points;exists R;auto)) as G.
   pose proof (singleton_bound _ _ _ U I B) as C. rewrite <-single_length in C by auto.
   unfold ct,deg,mass in *;lia.
Qed.

Lemma extra_miss37 F R a b S :
 Regular 4 F -> In R F -> In a R -> In b R -> 69<=length F ->
 9<=s F R a -> incl (supp F R a) S -> length (rest49 F a b)<=37 ->
 length (rest49 F a b)+1<=34+length (Meeting S (rest49 F a b)).
Proof.
 intros U I A B L M H V.
 destruct (extra_row37 _ _ _ _ U I A B L V) as (W&J&T&X&N).
 set (P:=singletons F R a).
 assert (K:PB 3 P) by (apply (apart_PB 2 _ _ (Lx_reg _ _ U) (link_in _ _ _ I A))).
 destruct (split_list P (fun t=>Disjoint t (setminus W R))) as [D|D].
 - intros t _;rewrite <-disjointb_correct;destruct (disjointb t (setminus W R));auto.
 - destruct D as (t&Q&E).
   assert (G:present (singletons F R a) t) by (exists t;split;auto using SetEq_refl).
   destruct (restore _ _ _ _ G) as (Z&Y&Y1&Y2).
   assert (DY:Disjoint Y W).
   { intros x Hx Wx;apply Y2 in Hx;destruct Hx as [->|Tx];[contradiction|].
     apply (E x Tx),in_setminus_iff;split;auto;intro R1;exact (Z x R1 Tx). }
   apply (two_group34 _ a b Y S [W] U Y1).
   + intros x Hx. apply Y2 in Hx;destruct Hx;auto. right;apply H,(support_in _ _ _ _ G);auto.
   + constructor;[auto|constructor].
   + intros w [<-|[]];auto.
   + intros w [<-|[]];auto.
 - exfalso. pose proof (transversal_min P _ K D) as Z.
   change (9<=length P) in M. unfold need in Z;rewrite (proj2 (Nat.leb_le _ _) M) in Z;lia.
Qed.

Lemma other_support69 F R a b i j g h u v p q t k C :
 valid_index73 i -> valid_index73 j -> width73 j=6 ->
 Tolls.names (singletons F R a) (pick73 i) g h ->
 Tolls.names (singletons F R b) (pick73 j) u v ->
 reversible73 i p=true -> reversible73 j q=true ->
 action73 p q t=overlap73 i h u -> clean_plan73 i j (t,k,C)=true ->
 incl (supp F R b) (rmap (joint73 p q g u) (points_pair73 i t)).
Proof.
 intros VI VJ WJ A B P Q Y T.
 destruct (named_external73 _ _ _ _ _ _ VJ B) as (_&W).
 pose proof (joint_second73 _ _ _ _ _ _ _ _ _ _ WJ P Q T Y (proj1 A) (proj1 (proj2 A))) as E.
 intros x K;apply W,in_rmap_iff in K as (y&V&->).
 apply in_base73 in V. destruct (inv_info73 _ _ _ Q V) as (D&_&_&H).
 apply in_rmap_iff;exists (fresh73 t (side73 q y));split.
 - exact (proj2 (clean_side73 _ _ _ _ _ (side73 q y) T ltac:(lia))).
 - rewrite E,H by lia;auto.
Qed.

Lemma rest_flip69 F a b : rest49 F a b=rest49 F b a.
Proof.
 unfold rest49. apply filter_ext;intro W;rewrite orb_comm;auto.
Qed.
