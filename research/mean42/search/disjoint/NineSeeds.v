Require Export GridBase Branches.
Import ListNotations. Local Open Scope nat_scope.

Definition nine_types F:=exists a b c d e,circuit F a b c d e /\
 (exists r,In r (skipn 3 shapes) /\ In (sides a b c d e) (orbit r)) /\
 (forall R, In R F -> num R [a;b;c;d;e]<=2 /\ 2<=width R (points [a;b;c;d;e])<=4).

Definition eight_types F:=exists a b c d e,circuit F a b c d e /\
 (exists r,In r (skipn 4 shapes) /\ In (sides a b c d e) (orbit r)) /\
 (forall R, In R F -> num R [a;b;c;d;e]<=2 /\ 2<=width R (points [a;b;c;d;e])<=4).

Lemma low_corner F a b c d e : Regular 4 F -> length F=69 -> circuit F a b c d e ->
 width c d=3 -> eight_types F.
Proof.
 intros U L P W.
 destruct (induced _ _ _ _ _ _ U P) as (_&_&BC&_&DE&_).
 rewrite <-disjointb_correct,Bool.not_true_iff_false,disjointb_false_iff in BC,DE.
 destruct BC as (x&X1&X2),DE as (y&Y1&Y2).
 destruct (split_list (free F b c d e) (fun R=>~(width R b=2 /\ width e R=2))) as [(R&V&Z)|S].
 { intros R I;lia. }
 2:{ exfalso. apply (no_grid _ _ _ _ _ _ _ y
       (host_box _ _ _ _ _ _ _ U P W X1 X2 ltac:(intros R K;specialize (S R K);lia)) Y2).
     - intros R K;apply in_free in K as (_&K&_);exact (K _ Y1).
     - exact (seven_free _ _ _ _ _ _ U L P W).
     - exact (host_count _ _ _ _ _ _ _ _ U L P W X1 X2 Y1 Y2). }
 apply in_free in V as (V&D&C&A&B).
 assert (H:circuit F R b c d e).
 { destruct P as (I&_&bd&ce&_&eb). split.
   - intros z [<-|T];[auto|apply I;right;auto].
   - auto 8 using Disjoint_sym. }
 exists R,b,c,d,e;split;auto.
 split;[|intros T K;exact (trace _ _ _ _ _ _ _ U H K)].
 destruct (proj2 (Pentagon.classify _ _ _ _ _ _ U H)) as (r&[J|[J|[J|[J|J]]]]&K).
 - subst r;change (In (sides R b c d e) (repeat [2;2;2;2;2] 10)) in K.
   apply repeat_spec in K;unfold sides in K;congruence.
 - subst r. unfold sides in K. simpl in K.
   repeat destruct K as [K|K];try contradiction;injection K;lia.
 - subst r. unfold sides in K. simpl in K.
   repeat destruct K as [K|K];try contradiction;injection K;lia.
 - subst r. unfold sides in K. simpl in K.
   repeat destruct K as [K|K];try contradiction;injection K;lia.
 - exists r;auto.
Qed.
Lemma lower_three F a b c d e : Regular 4 F -> length F=69 -> circuit F a b c d e ->
 In 3 (sides a b c d e) -> eight_types F.
Proof.
 intros U L P K. pose proof (next_circuit _ _ _ _ _ _ P) as Q.
 pose proof (next_circuit _ _ _ _ _ _ Q) as R.
 pose proof (next_circuit _ _ _ _ _ _ R) as S.
 pose proof (next_circuit _ _ _ _ _ _ S) as T.
 destruct K as [K|[K|[K|[K|[K|[]]]]]];
  [apply (low_corner _ _ _ _ _ _ U L S)|apply (low_corner _ _ _ _ _ _ U L T)|
   apply (low_corner _ _ _ _ _ _ U L P)|apply (low_corner _ _ _ _ _ _ U L Q)|
   apply (low_corner _ _ _ _ _ _ U L R)];auto.
Qed.
Lemma nine_from_eight F : eight_types F -> nine_types F.
Proof.
 intros (a&b&c&d&e&P&(r&I&K)&V);exists a,b,c,d,e;split;auto.
 split;auto;exists r;split;auto;right;auto.
Qed.
Theorem lower_ten F : Regular 4 F -> length F=69 -> ten F -> nine_types F.
Proof.
 intros U L (a&b&c&d&e&P&(r&[J|J]&K)&V).
 - apply nine_from_eight,(lower_three _ _ _ _ _ _ U L P). subst r.
   assert (A:forallb (fun w=>memb 3 w) (orbit [1;2;2;1;3])=true) by reflexivity.
   rewrite forallb_forall in A;apply memb_true_iff,A;exact K.
 - exists a,b,c,d,e;split;auto. split;auto. exists r;auto.
Qed.
Theorem branches69 F : Regular 4 F -> length F=69 ->
 (exists L x, incl L F /\ Regular 4 L /\ Intersecting L /\ length L=35 /\ narrow L x) \/
 (nine_types F /\ forall R, In R F -> 19<=num R F).
Proof.
 intros U L. destruct (both_branches _ U L) as [A|[B C]];[auto|right;split;[apply lower_ten;auto|auto]].
Qed.
Theorem via_nine_and_35 :
 (forall L x, Regular 4 L -> Intersecting L -> length L=35 -> narrow L x -> False) ->
 (forall F, Regular 4 F -> length F=69 -> nine_types F ->
   (forall R, In R F -> 19<=num R F) -> False) ->
 IotaRate.GAtMost 4 68.
Proof.
 intros A B. apply via_ten_and_35;auto.
 intros F U L T;apply (B F U L),lower_ten;auto.
Qed.
