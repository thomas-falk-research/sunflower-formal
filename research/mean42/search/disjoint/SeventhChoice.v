Require Export CutFour.
Import ListNotations. Local Open Scope nat_scope.
Definition any_seven l := match l with
 | [a;b;c;d;e]=>disjointb a c && disjointb b d && disjointb c e &&
 disjointb d a && disjointb e b &&
 existsb (fun r=>seedb (orbit r) (sides a b c d e)) (skipn 5 shapes)
 | _=>false end.
Lemma decide_seven F : seven_choice F \/ ~seven_choice F.
Proof.
 destruct (split_list (Neighbourhoods.tuples F 5) (fun l=>any_seven l=true)) as [(l&J&K)|N].
 - intros l I;destruct (any_seven l);intuition discriminate.
 - left;apply tuple_spec in J as [I L].
   destruct l as [|a [|b [|c [|d [|e [|s t]]]]]];try discriminate.
   exists a,b,c,d,e;cbn [any_seven] in K.
   rewrite !andb_true_iff,!disjointb_correct,existsb_exists in K.
   destruct K as (V&r&R&W). split;[unfold circuit;tauto|exists r;split;[auto|apply seedb_spec,W]].
 - right;intros (a&b&c&d&e&(I&J)&r&R&W).
   apply (N [a;b;c;d;e] ltac:(apply tuple_spec;split;auto)).
   cbn [any_seven]. rewrite !andb_true_iff,!disjointb_correct,existsb_exists.
   split;[tauto|exists r;rewrite seedb_spec;auto].
Qed.
Lemma orbit11213 F a b c d e : Regular 4 F -> length F=69 -> circuit F a b c d e ->
 In (sides a b c d e) (orbit [1;1;2;1;3]) -> seven_choice F.
Proof.
 intros U L P K. destruct (decide_seven F) as [H|H];auto;exfalso.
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
 - apply (exclude11213 _ _ _ _ _ _ U L P);auto;unfold target5;repeat split;lia.
 - apply (exclude11213 _ _ _ _ _ _ U L T);auto;unfold target5;repeat split;lia.
 - apply (exclude11213 _ _ _ _ _ _ U L S);auto;unfold target5;repeat split;lia.
 - apply (exclude11213 _ _ _ _ _ _ U L R);auto;unfold target5;repeat split;lia.
 - apply (exclude11213 _ _ _ _ _ _ U L Q);auto;unfold target5;repeat split;lia.
 - apply (exclude11213 _ _ _ _ _ _ U L P1);auto;unfold target5;repeat split;lia.
 - apply (exclude11213 _ _ _ _ _ _ U L Q1);auto;unfold target5;repeat split;lia.
 - apply (exclude11213 _ _ _ _ _ _ U L R1);auto;unfold target5;repeat split;lia.
 - apply (exclude11213 _ _ _ _ _ _ U L S1);auto;unfold target5;repeat split;lia.
 - apply (exclude11213 _ _ _ _ _ _ U L T1);auto;unfold target5;repeat split;lia.
Qed.
Definition seven_types F:=exists a b c d e,circuit F a b c d e /\
 (exists r,In r (skipn 5 shapes) /\ In (sides a b c d e) (orbit r)) /\
 (forall R, In R F -> num R [a;b;c;d;e]<=2 /\ 2<=width R (points [a;b;c;d;e])<=4).
Theorem seven_from_eight F : Regular 4 F -> length F=69 -> eight_types F -> seven_types F.
Proof.
 intros U L (a&b&c&d&e&P&(r&[J|J]&K)&V).
 - subst r. destruct (orbit11213 _ _ _ _ _ _ U L P K) as (s&t&u&v&w&Q&T).
   exists s,t,u,v,w;split;auto;split;auto;intros R I;apply (trace _ _ _ _ _ _ _ U Q I).
 - exists a,b,c,d,e;split;auto;split;auto;exists r;auto.
Qed.
