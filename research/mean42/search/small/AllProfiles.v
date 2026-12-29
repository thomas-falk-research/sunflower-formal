(** Replay the full ledger inside Coq. Enumerate each exception count
    separately. This also keeps the largest list comparison small. *)
Require Import Ten Range Remaining Filtered11 Further Eleven.
Import ListNotations. Local Open Scope Z_scope.

Definition fill_splits n (v:hist4) x y :=
 let '(a,b,c,d):=v in
 let z:=12-3*(a+x)-2*(b+y)-c in
 let w:=18-n-x-y-z in
 if (0<=?z)&&(0<=?w) then [(v,(x,y,z,w))] else [].

Definition keep_hist n a b c :=
 let d:=n-a-b-c in let h:=(a,b,c,d) in
 if (0<=?d)&&(14400<=?score 960 1680 1500 1200 h)
   &&(10080<=?score 330 1020 990 1120 h)&&(14400<=?score 960 1540 1692 1200 h)
   &&(43992<=?marked_score h)&&passes11 (h,(0,0,0,0))
 then flat_map (fun x=>flat_map (fill_splits n h x) (interval 7)) (interval 5)
 else [].

Definition earlier n :=
 flat_map (fun a=>flat_map (fun b=>flat_map (keep_hist n a b) (interval 13))
   (interval 7)) (interval 5).

Lemma enumerated n a b c d x y z w :
 0<=a -> 0<=b -> 0<=c -> 0<=d -> 0<=x -> 0<=y -> 0<=z -> 0<=w ->
 a+b+c+d=n -> x+y+z+w=18-n -> 3*(a+x)+2*(b+y)+c+z=12 ->
 margins (a,b,c,d) -> 43992<=marked_score (a,b,c,d) -> extra_limits (a,b,c,d) ->
 In ((a,b,c,d),(x,y,z,w)) (earlier n).
Proof.
 intros A B C D X Y Z W P Q T [L [M N]] J K.
 replace d with (n-a-b-c) in * by lia.
 replace w with (18-n-x-y-z) in * by lia.
 replace z with (12-3*(a+x)-2*(b+y)-c) in * by lia.
 unfold earlier. apply in_flat_map. exists a. split;[apply in_interval;lia|].
 apply in_flat_map. exists b. split;[apply in_interval;lia|].
 apply in_flat_map. exists c. split;[apply in_interval;lia|].
 unfold keep_hist. cbv zeta.
 rewrite (proj2 (Z.leb_le _ _) D),(proj2 (Z.leb_le _ _) L),
   (proj2 (Z.leb_le _ _) M),(proj2 (Z.leb_le _ _) N),(proj2 (Z.leb_le _ _) J).
 rewrite (proj2 (check11 ((a,b,c,n-a-b-c),(0,0,0,0))) K).
 cbn [andb]. apply in_flat_map. exists x. split;[apply in_interval;lia|].
 apply in_flat_map. exists y. split;[apply in_interval;lia|].
 unfold fill_splits. cbv zeta.
 rewrite (proj2 (Z.leb_le _ _) Z),(proj2 (Z.leb_le _ _) W). left;auto.
Qed.

Theorem earlier_coverage F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (points F)=18 ->
 11<=mass (exceptions F)<=18 /\ In (profile F) (earlier (mass (exceptions F))).
Proof.
 intros U L B S. pose proof (at_least_eleven _ U L B S) as E.
 assert (P:Permutation (points F) (split_points F++exceptions F)) by apply part_perm.
 pose proof (incidence_budget 4 F U) as D. rewrite (tsum_perm _ _ _ P),tsum_app in D.
 assert (Q:mass (split_points F)=18-mass (exceptions F)).
 { unfold mass in *. rewrite (Permutation_length P),app_length in S. lia. }
 split;[unfold mass in *;lia|].
 assert (V:mass F=69) by (unfold mass;rewrite L;auto).
 pose proof (totals F (exceptions F) B ltac:(intros y I;apply exceptional_points in I;tauto)) as A.
 pose proof (totals F (split_points F) B ltac:(intros y I;apply filter_In in I;tauto)) as C.
 pose proof (profile_limits _ U L B S) as R. pose proof (marked_limit _ U L B S) as T.
 pose proof (further_limits _ U L B S) as J.
 unfold profile,exceptional_hist in *.
 destruct (hist F (exceptions F)) as [[[a b] c] d].
 destruct (hist F (split_points F)) as [[[x y] z] w].
 destruct A as (A1&A2&A3&A4&A5&A6),C as (C1&C2&C3&C4&C5&C6).
 apply enumerated;auto;lia.
Qed.

Definition passes_short (p:hist4*hist4) :=
 let h:=fst p in let '(x,_,_,_):=snd p in
 (20160+408*x<=?score 3372 2352 2100 1680 h) &&
 (20160+252*x<=?score 1344 2352 2100 1680 h) &&
 (20160+840*x<=?score 2280 3360 2100 1680 h).
Definition survivors n := filter passes_short (earlier n).
Definition counts (f:Z->list (hist4*hist4)) :=
 map (fun i=>length (f (11+i))) (interval 8).
Theorem ledger_counts :
 counts earlier=[139;313;309;257;191;122;61;19]%nat /\
 counts survivors=[121;281;304;257;191;122;61;19]%nat.
Proof. split; vm_compute; reflexivity. Qed.
Print Assumptions earlier_coverage.
Print Assumptions ledger_counts.

Definition low_point_test n (p:hist4*hist4) :=
 let '((a,_,_,_),(x,_,_,_)):=p in (10+x<=?n)&&(9+a+x<=?n).
Lemma low_point_check : forallb (fun i=>forallb (low_point_test (11+i)) (survivors (11+i)))
 (interval 8)=true.
Proof. vm_compute. reflexivity. Qed.
Lemma low_points n p : 11<=n<=18 -> In p (survivors n) -> low_point_test n p=true.
Proof.
 intros B I. pose proof low_point_check as T. rewrite forallb_forall in T.
 specialize (T (n-11) ltac:(apply in_interval;lia)).
 replace (11+(n-11)) with n in T by lia. rewrite forallb_forall in T;auto.
Qed.
Print Assumptions low_points.
