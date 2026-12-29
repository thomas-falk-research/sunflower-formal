(** Necessary histogram pairs at ten exceptions, including the split degrees.
    This enumeration depends only on the three indicated inequalities,
    total incidence, and the counts of split and exceptional points. *)
Require Import Ten.
Import ListNotations. Local Open Scope Z_scope.

Definition hist4 := (Z*Z*Z*Z)%type.
Definition number_at F X d :=
 mass (filter (fun x=>Nat.eqb (length (starF x F)) d) X).
Definition hist F X : hist4 :=
 (number_at F X 13,number_at F X 14,number_at F X 15,number_at F X 16).
Definition exceptional_hist F := hist F (exceptions F).
Definition score i j k l (v:hist4) :=
 let '(a,b,c,d):=v in i*a+j*b+k*c+l*d.

Lemma distribution (w:nat->Z) F X : in_band F -> incl X (points F) ->
 tally (fun x=>w (length (starF x F))) X=
 score (w 13%nat) (w 14%nat) (w 15%nat) (w 16%nat) (hist F X).
Proof.
 intros B. unfold score,hist,number_at,mass.
 induction X as [|x X IH];intro J;[cbn;ring|].
 specialize (IH (fun y I=>J y (or_intror I))).
 specialize (B _ (J x (in_eq _ _))). unfold Energy.deg,mass in B.
 cbn [tally filter]. rewrite IH.
 assert (P:length (starF x F)=13%nat \/ length (starF x F)=14%nat \/
   length (starF x F)=15%nat \/ length (starF x F)=16%nat) by lia.
 destruct P as [P|[P|[P|P]]];rewrite P;cbn [Nat.eqb length];
   repeat rewrite Nat2Z.inj_succ;ring.
Qed.

Definition split_points F := filter (splitb F) (points F).
Definition profile F := (exceptional_hist F,hist F (split_points F)).
Definition margins h :=
 14400<=score 960 1680 1500 1200 h /\
 10080<=score 330 1020 990 1120 h /\
 14400<=score 960 1540 1692 1200 h.

Definition interval n := map Z.of_nat (seq 0 n).
Definition choices_at a b c x y :=
 let d:=10-a-b-c in
 let z:=12-3*(a+x)-2*(b+y)-c in
 let w:=8-x-y-z in
 if (0<=?z)&&(0<=?w) then [((a,b,c,d),(x,y,z,w))] else [].
Definition extend_at a b c :=
 let d:=10-a-b-c in let h:=(a,b,c,d) in
 if (0<=?d)&&(14400<=?score 960 1680 1500 1200 h)
   &&(10080<=?score 330 1020 990 1120 h)&&(14400<=?score 960 1540 1692 1200 h)
 then flat_map (fun x=>flat_map (choices_at a b c x) (interval 9)) (interval 9)
 else [].
Definition remaining10 :=
 flat_map (fun a=>flat_map (fun b=>flat_map (extend_at a b) (interval 11))
   (interval 11)) (interval 11).

Lemma in_interval n x : 0<=x<Z.of_nat n -> In x (interval n).
Proof.
 intros H. unfold interval. apply in_map_iff. exists (Z.to_nat x).
 rewrite in_seq. split;lia.
Qed.
Lemma covers_remaining a b c d x y z w :
 0<=a -> 0<=b -> 0<=c -> 0<=d -> 0<=x -> 0<=y -> 0<=z -> 0<=w ->
 a+b+c+d=10 -> x+y+z+w=8 ->
 3*(a+x)+2*(b+y)+c+z=12 ->
 margins (a,b,c,d) -> In ((a,b,c,d),(x,y,z,w)) remaining10.
Proof.
 intros A B C D X Y Z W P Q T [L [M N]].
 replace d with (10-a-b-c) in * by lia.
 replace w with (8-x-y-z) in * by lia.
 replace z with (12-3*(a+x)-2*(b+y)-c) in * by lia.
 unfold remaining10. apply in_flat_map. exists a. split;[apply in_interval;lia|].
 apply in_flat_map. exists b. split;[apply in_interval;lia|].
 apply in_flat_map. exists c. split;[apply in_interval;lia|].
 unfold extend_at. cbv zeta.
 rewrite (proj2 (Z.leb_le _ _) D),(proj2 (Z.leb_le _ _) L),
   (proj2 (Z.leb_le _ _) M),(proj2 (Z.leb_le _ _) N).
 cbn [andb]. apply in_flat_map. exists x. split;[apply in_interval;lia|].
 apply in_flat_map. exists y. split;[apply in_interval;lia|].
 unfold choices_at. cbv zeta.
 rewrite (proj2 (Z.leb_le _ _) Z),(proj2 (Z.leb_le _ _) W). left;auto.
Qed.
Lemma twenty_left : length remaining10=20%nat.
Proof. exact (eq_refl 20%nat <: length remaining10=20%nat). Qed.
Definition must_mix t :=
 let '((a,b,c,d),_) := t:(hist4*hist4)%type in
 (a=?0)&&(0<?c)&&(0<?d).
Lemma mix_test : forallb must_mix remaining10=true.
Proof. exact (eq_refl true <: forallb must_mix remaining10=true). Qed.

Lemma totals F X : in_band F -> incl X (points F) ->
 let '(a,b,c,d):=hist F X in
 0<=a /\ 0<=b /\ 0<=c /\ 0<=d /\ a+b+c+d=mass X /\
 13*a+14*b+15*c+16*d=tally (Energy.deg F) X.
Proof.
 intros G J. pose proof (distribution (fun _=>1) F X G J) as E.
 rewrite (tally_const _ _ 1) in E by auto.
 pose proof (distribution Z.of_nat F X G J) as V.
 change (tally (Energy.deg F) X=score 13 14 15 16 (hist F X)) in V.
 unfold score,hist,number_at,mass in *. repeat split;lia.
Qed.

Theorem membership F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (points F)=18 -> mass (exceptions F)=10 -> margins (exceptional_hist F) ->
 In (profile F) remaining10.
Proof.
 intros U L B S E R.
 assert (P:Permutation (points F) (split_points F++exceptions F)) by apply part_perm.
 pose proof (incidence_budget 4 F U) as D. rewrite (tsum_perm _ _ _ P),tsum_app in D.
 assert (Q:mass (split_points F)=8).
 { unfold mass in *. rewrite (Permutation_length P),app_length in S. lia. }
 assert (V:mass F=69) by (unfold mass;rewrite L;auto).
 pose proof (totals F (exceptions F) B ltac:(intros y I;apply exceptional_points in I;tauto)) as A.
 pose proof (totals F (split_points F) B ltac:(intros y I;apply filter_In in I;tauto)) as C.
 unfold profile,exceptional_hist in *.
 destruct (hist F (exceptions F)) as [[[a b] c] d].
 destruct (hist F (split_points F)) as [[[x y] z] w].
 destruct A as (A1&A2&A3&A4&A5&A6),C as (C1&C2&C3&C4&C5&C6).
 apply covers_remaining;auto;lia.
Qed.
