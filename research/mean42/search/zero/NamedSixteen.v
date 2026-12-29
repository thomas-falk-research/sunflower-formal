(** The complete neighbour spectrum for a degree-16 exceptional point.
    The zero count refers to the actual support, with the centre removed. *)
Require Export RepCover NamedDegrees.
Import ListNotations. Local Open Scope nat_scope.

Definition lists16 :=
 [[13;2;1;0;6;4;0];[12;0;2;0;6;4;0];[10;0;0;0;6;0;4]].
Definition shapes_ok L :=
 if in_dec (list_eq_dec Nat.eq_dec) (counts15 L) lists16 then true else false.
Lemma shapes_checked : forallb (fun K=>shapes_ok (fam K)) reps16=true.
Proof. exact (eq_refl true <: forallb (fun K=>shapes_ok (fam K)) reps16=true). Qed.

Theorem degree16_profiles F x : Regular 4 F -> In x (points F) ->
 Energy.deg F x=16%Z -> splitb F x=false -> In (counts15 (Lx x F)) lists16.
Proof.
 intros G I D E. unfold Energy.deg,mass in D.
 assert (B:length (starF x F)=16) by lia.
 destruct (in_dec (list_eq_dec Nat.eq_dec) (counts15 (Lx x F)) lists16);auto.
 exfalso. apply (catalogue16 _ _ G I B E). intro H.
 assert (T:length (Lx x F)=16) by (rewrite Lx_eq,map_length;auto).
 destruct (reindex_rep _ _ _ _ _ (Lx_reg x _ G) T maps_ok16 H) as (K&g&h&J&Z&V&P&R&S).
 apply n. rewrite (same_counts15 _ _ _ _ Z P R S).
 pose proof shapes_checked as A. rewrite forallb_forall in A. specialize (A _ J).
 unfold shapes_ok in A. destruct (in_dec _ _ _);[auto|discriminate].
Qed.

Definition neighbour_hist F x :=
 map (fun d=>length (filter (fun y=>Z.eqb (Z.of_nat d) (qxy F x y)) (strip x (points F))))
     [0;1;2;3;4;5;6].
Lemma positive_neighbours F x d : 0<d ->
 length (filter (fun y=>Z.eqb (Z.of_nat d) (qxy F x y)) (strip x (points F))) =
 length (filter (Z.eqb (Z.of_nat d)) (map (Energy.deg (Lx x F)) (points (Lx x F)))).
Proof.
 intro D. set (p:=fun y=>Z.eqb (Z.of_nat d) (qxy F x y)).
 assert (V:Permutation (filter p (strip x (points F))) (filter p (points (Lx x F)))).
 { apply NoDup_Permutation.
   - apply NoDup_filter. unfold strip. apply NoDup_filter,points_NoDup.
   - apply NoDup_filter,points_NoDup.
   - intros y. rewrite !filter_In. split.
     + intros [_ Y]. split;auto. destruct (in_dec Nat.eq_dec y (points (Lx x F)));auto.
       unfold p,qxy in Y. rewrite (zero_deg _ _ n) in Y. apply Z.eqb_eq in Y;lia.
     + intros [I Y]. split;auto. apply in_points in I as (A&J&K).
       rewrite Lx_eq in J. apply in_map_iff in J as (R&<-&J). apply filter_In in J as [J _].
       apply in_strip in K. apply in_strip. split;[apply in_points;exists R;tauto|tauto]. }
 rewrite (Permutation_length V). generalize (points (Lx x F)).
 intro L. induction L as [|y L IH];auto. cbn [filter map]. unfold p,qxy in *.
 destruct (Z.eqb _ _);cbn [length];auto.
Qed.

Definition distributions16 :=
 [[4;2;1;0;6;4;0];[5;0;2;0;6;4;0];[7;0;0;0;6;0;4]].
Theorem spectrum16 F x : Regular 4 F -> mass (points F)=18%Z -> In x (points F) ->
 Energy.deg F x=16%Z -> splitb F x=false -> In (neighbour_hist F x) distributions16.
Proof.
 intros G S I D E. pose proof (degree16_profiles _ _ G I D E) as H.
 assert (B:neighbour_hist F x=zero_count F x::tl (counts15 (Lx x F))).
 { unfold neighbour_hist,zero_count,counts15. cbn [map tl]. apply f_equal2.
   - apply f_equal. apply filter_ext. intro y. apply Z.eqb_sym.
   - rewrite !positive_neighbours by lia. reflexivity. }
 rewrite B. pose proof (zero_budget _ _ I) as P. unfold mass in S.
 assert (Q:hd 0 (counts15 (Lx x F))=length (points (Lx x F))) by
    (unfold counts15;cbn [hd];apply map_length).
 destruct H as [H|[H|[H|[]]]];rewrite <-H in Q|-*;cbn [tl hd] in Q|-*.
 - left. f_equal;lia.
 - right;left. f_equal;lia.
 - right;right;left. f_equal;lia.
Qed.
Corollary six_neighbours F x : Regular 4 F -> mass (points F)=18%Z -> In x (points F) ->
 Energy.deg F x=16%Z -> splitb F x=false ->
 length (filter (fun y=>Z.eqb 4 (qxy F x y)) (strip x (points F)))=6.
Proof.
 intros G S I D E. pose proof (spectrum16 _ _ G S I D E) as T.
 change (nth 4 (neighbour_hist F x) 0=6).
 destruct T as [T|[T|[T|[]]]];rewrite <-T;reflexivity.
Qed.
Print Assumptions degree16_profiles.
Print Assumptions spectrum16.
Print Assumptions six_neighbours.
