Require Export PivotSix AnchorSix.
Import ListNotations. Local Open Scope nat_scope.
Lemma exclude11222 F a b c d e : Regular 4 F -> length F=69 -> circuit F a b c d e ->
 target6 a b c d e -> ~six_choice F -> False.
Proof.
 intros U D P T Z. destruct (plant6 _ _ _ _ _ _ U P T Z) as (H&g&L&G&N).
 exact (labeled_six _ _ _ L G N D).
Qed.
Definition any_six l := match l with
 | [a;b;c;d;e]=>disjointb a c && disjointb b d && disjointb c e &&
 disjointb d a && disjointb e b &&
 existsb (fun r=>seedb (orbit r) (sides a b c d e)) sixrep
 | _=>false end.
Lemma decide_six F : six_choice F \/ ~six_choice F.
Proof.
 destruct (split_list (Neighbourhoods.tuples F 5) (fun l=>any_six l=true)) as [(l&J&K)|N].
 - intros l I;destruct (any_six l);intuition discriminate.
 - left;apply tuple_spec in J as [I L].
   destruct l as [|a [|b [|c [|d [|e [|s t]]]]]];try discriminate.
   exists a,b,c,d,e;cbn [any_six] in K.
   rewrite !andb_true_iff,!disjointb_correct,existsb_exists in K.
   destruct K as (V&r&R&W). split;[unfold circuit;tauto|exists r;split;[auto|apply seedb_spec,W]].
 - right;intros (a&b&c&d&e&(I&J)&r&R&W).
   apply (N [a;b;c;d;e] ltac:(apply tuple_spec;split;auto)).
   cbn [any_six]. rewrite !andb_true_iff,!disjointb_correct,existsb_exists.
   split;[tauto|exists r;rewrite seedb_spec;auto].
Qed.
Lemma orbit11222 F a b c d e : Regular 4 F -> length F=69 -> circuit F a b c d e ->
 In (sides a b c d e) (orbit [1;1;2;2;2]) -> six_choice F.
Proof.
 intros U L P K. destruct (decide_six F) as [H|H];auto;exfalso.
 destruct (circuit_members _ _ _ _ _ _ P) as (A&B&C&D&E).
 assert (P1:circuit F a e d c b).
 { destruct P as (I&ac&bd&ce&da&eb);split.
   - intros z [<-|[<-|[<-|[<-|[<-|[]]]]]];auto.
   - auto 8 using Disjoint_sym. }
 pose proof (next_circuit _ _ _ _ _ _ P) as Q.
 pose proof (next_circuit _ _ _ _ _ _ Q) as R.
 pose proof (next_circuit _ _ _ _ _ _ R) as S.
 pose proof (next_circuit _ _ _ _ _ _ S) as T.
 pose proof (next_circuit _ _ _ _ _ _ P1) as Q1.
 pose proof (next_circuit _ _ _ _ _ _ Q1) as R1.
 pose proof (next_circuit _ _ _ _ _ _ R1) as S1.
 pose proof (next_circuit _ _ _ _ _ _ S1) as T1.
 pose proof (width_sym _ _ _ U A B);pose proof (width_sym _ _ _ U B C).
 pose proof (width_sym _ _ _ U C D);pose proof (width_sym _ _ _ U D E).
 pose proof (width_sym _ _ _ U E A).
 unfold sides in K;cbn [orbit rotations map seq skipn firstn rev app In] in K;
 repeat destruct K as [K|K];try contradiction;injection K;intros.
 - apply (exclude11222 _ _ _ _ _ _ U L P);auto;unfold target6;repeat split;lia.
 - apply (exclude11222 _ _ _ _ _ _ U L T);auto;unfold target6;repeat split;lia.
 - apply (exclude11222 _ _ _ _ _ _ U L S);auto;unfold target6;repeat split;lia.
 - apply (exclude11222 _ _ _ _ _ _ U L R);auto;unfold target6;repeat split;lia.
 - apply (exclude11222 _ _ _ _ _ _ U L Q);auto;unfold target6;repeat split;lia.
 - apply (exclude11222 _ _ _ _ _ _ U L P1);auto;unfold target6;repeat split;lia.
 - apply (exclude11222 _ _ _ _ _ _ U L Q1);auto;unfold target6;repeat split;lia.
 - apply (exclude11222 _ _ _ _ _ _ U L R1);auto;unfold target6;repeat split;lia.
 - apply (exclude11222 _ _ _ _ _ _ U L S1);auto;unfold target6;repeat split;lia.
 - apply (exclude11222 _ _ _ _ _ _ U L T1);auto;unfold target6;repeat split;lia.
Qed.
Definition six_types F:=exists a b c d e,circuit F a b c d e /\
 (exists r,In r sixrep /\ In (sides a b c d e) (orbit r)) /\
 (forall R, In R F -> num R [a;b;c;d;e]<=2 /\ 2<=width R (points [a;b;c;d;e])<=4).
