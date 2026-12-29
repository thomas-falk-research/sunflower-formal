(** Eleven exceptions, seven split points, and a deficit of twelve
    from degree sixteen. The four additional inequalities are checked
    on actual families in Further. *)
Require Import Ten Range Remaining.
Import ListNotations. Local Open Scope Z_scope.

Definition extra_limits h :=
 15408<=Remaining.score 734 2140 1326 2028 h /\
 12708<=Remaining.score 7106 1152 9506 1156 h /\
 11268<=Remaining.score 344 1030 1230 1146 h /\
 43740<=Remaining.score 1263 4004 6271 4030 h.

Definition passes11 (p:hist4*hist4) :=
 let h:=fst p in
 (15408<=?Remaining.score 734 2140 1326 2028 h) &&
 (12708<=?Remaining.score 7106 1152 9506 1156 h) &&
 (11268<=?Remaining.score 344 1030 1230 1146 h) &&
 (43740<=?Remaining.score 1263 4004 6271 4030 h).

Lemma check11 p : passes11 p=true <-> extra_limits (fst p).
Proof. unfold passes11,extra_limits. rewrite !andb_true_iff,!Z.leb_le. tauto. Qed.

Definition choices11 a b c x y :=
 let d:=11-a-b-c in
 let z:=12-3*(a+x)-2*(b+y)-c in
 let w:=7-x-y-z in
 if (0<=?z)&&(0<=?w) then [((a,b,c,d),(x,y,z,w))] else [].
Definition extend11 a b c :=
 let d:=11-a-b-c in let h:=(a,b,c,d) in
 if (0<=?d)&&(14400<=?Remaining.score 960 1680 1500 1200 h)
   &&(10080<=?Remaining.score 330 1020 990 1120 h)&&(14400<=?Remaining.score 960 1540 1692 1200 h)
 then flat_map (fun x=>flat_map (choices11 a b c x) (interval 8)) (interval 8)
 else [].
Definition initial11 :=
 flat_map (fun a=>flat_map (fun b=>flat_map (extend11 a b) (interval 12))
   (interval 12)) (interval 12).

Lemma covers11 a b c d x y z w :
 0<=a -> 0<=b -> 0<=c -> 0<=d -> 0<=x -> 0<=y -> 0<=z -> 0<=w ->
 a+b+c+d=11 -> x+y+z+w=7 ->
 3*(a+x)+2*(b+y)+c+z=12 ->
 margins (a,b,c,d) -> In ((a,b,c,d),(x,y,z,w)) initial11.
Proof.
 intros A B C D X Y Z W P Q T [L [M N]].
 replace d with (11-a-b-c) in * by lia.
 replace w with (7-x-y-z) in * by lia.
 replace z with (12-3*(a+x)-2*(b+y)-c) in * by lia.
 unfold initial11. apply in_flat_map. exists a. split;[apply in_interval;lia|].
 apply in_flat_map. exists b. split;[apply in_interval;lia|].
 apply in_flat_map. exists c. split;[apply in_interval;lia|].
 unfold extend11. cbv zeta.
 rewrite (proj2 (Z.leb_le _ _) D),(proj2 (Z.leb_le _ _) L),
   (proj2 (Z.leb_le _ _) M),(proj2 (Z.leb_le _ _) N).
 cbn [andb]. apply in_flat_map. exists x. split;[apply in_interval;lia|].
 apply in_flat_map. exists y. split;[apply in_interval;lia|].
 unfold choices11. cbv zeta.
 rewrite (proj2 (Z.leb_le _ _) Z),(proj2 (Z.leb_le _ _) W). left;auto.
Qed.
Theorem prior11 F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (points F)=18 -> mass (exceptions F)=11 -> margins (exceptional_hist F) ->
 In (profile F) initial11.
Proof.
 intros U L B S E R.
 assert (P:Permutation (points F) (split_points F++exceptions F)) by apply part_perm.
 pose proof (incidence_budget 4 F U) as D. rewrite (tsum_perm _ _ _ P),tsum_app in D.
 assert (Q:mass (split_points F)=7).
 { unfold mass in *. rewrite (Permutation_length P),app_length in S. lia. }
 assert (V:mass F=69) by (unfold mass;rewrite L;auto).
 pose proof (totals F (exceptions F) B ltac:(intros y I;apply exceptional_points in I;tauto)) as A.
 pose proof (totals F (split_points F) B ltac:(intros y I;apply filter_In in I;tauto)) as C.
 unfold profile,exceptional_hist in *.
 destruct (hist F (exceptions F)) as [[[a b] c] d].
 destruct (hist F (split_points F)) as [[[x y] z] w].
 destruct A as (A1&A2&A3&A4&A5&A6),C as (C1&C2&C3&C4&C5&C6).
 apply covers11;auto;lia.
Qed.

Definition remaining11 := filter passes11 initial11.
Lemma counts11 : length initial11=156%nat /\ length remaining11=139%nat.
Proof. split;vm_compute;reflexivity. Qed.
Definition need11 (p:hist4*hist4) :=
 let '(a,b,c,d):=fst p in
 (a<=?1)&&(b<=?5)&&(1<=?c)&&(c<=?9)&&(1<=?d)&&(d<=?7).
Lemma requirements11 : forallb need11 remaining11=true.
Proof. exact (eq_refl true <: forallb need11 remaining11=true). Qed.
