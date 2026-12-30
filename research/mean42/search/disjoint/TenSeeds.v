Require Export Slide.
Import ListNotations. Local Open Scope nat_scope.

Definition ten F:=exists a b c d e,circuit F a b c d e /\
 (exists r,In r (skipn 2 shapes) /\ In (sides a b c d e) (orbit r)) /\
 (forall R, In R F -> num R [a;b;c;d;e]<=2 /\ 2<=width R (points [a;b;c;d;e])<=4).

Lemma replaceable F a b c d e : Regular 4 F -> length F=69 -> circuit F a b c d e ->
 width c d=3 -> ten F.
Proof.
 intros U L P W.
 pose proof (seven_free _ _ _ _ _ _ U L P W) as G.
 destruct (free F b c d e) as [|R S] eqn:E;[simpl in G;lia|].
 assert (V:In R (free F b c d e)) by (rewrite E;left;auto).
 apply in_free in V as (V&D&C&A&B).
 assert (H:circuit F R b c d e).
 { destruct P as (I&_&bd&ce&_&eb). split.
   - intros z [<-|T];[auto|apply I;right;auto].
   - auto 8 using Disjoint_sym. }
 exists R,b,c,d,e;split;auto.
 split;[|intros T K;exact (trace _ _ _ _ _ _ _ U H K)].
 destruct (proj2 (Pentagon.classify _ _ _ _ _ _ U H)) as (r&[J|[J|J]]&K).
 - subst r;change (In (sides R b c d e) (repeat [2;2;2;2;2] 10)) in K.
   apply repeat_spec in K;unfold sides in K;congruence.
 - subst r. unfold sides in K. simpl in K.
   repeat destruct K as [K|K];try contradiction;injection K;lia.
 - exists r;auto.
Qed.
Lemma rotate_three F a b c d e : Regular 4 F -> length F=69 -> circuit F a b c d e ->
 In 3 (sides a b c d e) -> ten F.
Proof.
 intros U L P K. pose proof (next_circuit _ _ _ _ _ _ P) as Q.
 pose proof (next_circuit _ _ _ _ _ _ Q) as R.
 pose proof (next_circuit _ _ _ _ _ _ R) as S.
 pose proof (next_circuit _ _ _ _ _ _ S) as T.
 destruct K as [K|[K|[K|[K|[K|[]]]]]];
  [apply (replaceable _ _ _ _ _ _ U L S)|apply (replaceable _ _ _ _ _ _ U L T)|
   apply (replaceable _ _ _ _ _ _ U L P)|apply (replaceable _ _ _ _ _ _ U L Q)|
   apply (replaceable _ _ _ _ _ _ U L R)];auto.
Qed.
Theorem ten_types F : Regular 4 F -> length F=69 -> eleven F -> ten F.
Proof.
 intros U L (a&b&c&d&e&P&(r&[J|J]&K)&V).
 - apply (rotate_three _ _ _ _ _ _ U L P). subst r.
   assert (A:forallb (fun w=>memb 3 w) (orbit [1;1;3;1;3])=true) by reflexivity.
   rewrite forallb_forall in A;apply memb_true_iff,A;exact K.
 - exists a,b,c,d,e;split;auto. split;auto. exists r;auto.
Qed.
Theorem bipartite_or_ten F : Regular 4 F -> length F=69 -> bipartite F \/ ten F.
Proof. intros U L;destruct (unrestricted69 _ U L);auto using ten_types. Qed.
