Require Export Six69 TraceCuts.
Import ListNotations. Local Open Scope nat_scope.
Definition is_cycle_of reps l := match l with
 | [a;b;c;d;e]=>disjointb a c && disjointb b d && disjointb c e &&
 disjointb d a && disjointb e b &&
 existsb (fun r=>seedb (orbit r) (sides a b c d e)) reps
 | _=>false end.
Lemma decide_cycles reps F : cycle_in reps F \/ ~cycle_in reps F.
Proof.
 destruct (split_list (Neighbourhoods.tuples F 5) (fun l=>is_cycle_of reps l=true)) as [(l&J&K)|N].
 - intros l I;destruct (is_cycle_of reps l);intuition discriminate.
 - left;apply tuple_spec in J as [I L].
   destruct l as [|a [|b [|c [|d [|e [|s t]]]]]];try discriminate.
   exists a,b,c,d,e;cbn [is_cycle_of] in K.
   rewrite !andb_true_iff,!disjointb_correct,existsb_exists in K.
   destruct K as (V&r&R&W). split;[unfold circuit;tauto|exists r;split;[auto|apply seedb_spec,W]].
 - right;intros (a&b&c&d&e&(I&J)&r&R&W).
   apply (N [a;b;c;d;e] ltac:(apply tuple_spec;split;auto)).
   cbn [is_cycle_of]. rewrite !andb_true_iff,!disjointb_correct,existsb_exists.
   split;[tauto|exists r;rewrite seedb_spec;auto].
Qed.

Definition oriented F v := exists a b c d e,circuit F a b c d e /\ sides a b c d e=v.
Lemma orient F a b c d e i j k l m :
 Regular 4 F -> circuit F a b c d e -> In (sides a b c d e) (orbit [i;j;k;l;m]) ->
 oriented F [i;j;k;l;m].
Proof.
 intros U P K.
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
 - do 5 eexists;split;[exact P|unfold sides;congruence].
 - do 5 eexists;split;[exact T|unfold sides;congruence].
 - do 5 eexists;split;[exact S|unfold sides;congruence].
 - do 5 eexists;split;[exact R|unfold sides;congruence].
 - do 5 eexists;split;[exact Q|unfold sides;congruence].
 - do 5 eexists;split;[exact P1|unfold sides;congruence].
 - do 5 eexists;split;[exact Q1|unfold sides;congruence].
 - do 5 eexists;split;[exact R1|unfold sides;congruence].
 - do 5 eexists;split;[exact S1|unfold sides;congruence].
 - do 5 eexists;split;[exact T1|unfold sides;congruence].
Qed.
