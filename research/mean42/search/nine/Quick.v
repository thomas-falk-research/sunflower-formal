(** Memoize the small offer lists. Larger dictionaries use the original
    generator, so there is no ambient support restriction. *)
Require Export SearchSound.
From Coq Require Import NArith.
Import ListNotations. Local Open Scope nat_scope.

Definition cache P := map (offers P) (seq 0 17).
Definition lookup P (rows:list (list (N*nat))) n :=
 match nth_error rows n with
 | Some x=>x
 | None=>offers P n
 end.
Lemma lookup_ok P n : lookup P (cache P) n=offers P n.
Proof.
 unfold lookup,cache. rewrite nth_error_map.
 destruct (lt_dec n 17) as [H|H].
 - rewrite (nth_error_nth' _ 0%nat ltac:(rewrite seq_length;exact H)),seq_nth by auto. reflexivity.
 - rewrite (proj2 (nth_error_None (seq 0 17) n) ltac:(rewrite seq_length;lia));reflexivity.
Qed.

Definition guard (a b:N) := (N.lor a b,N.land a b,a,b).
Fixpoint guards (K:list N) :=
 match K with
 | []=>[]
 | a::L=>map (guard a) L ++ guards L
 end.
Definition reject (y:N) r :=
 let '(u,v,a,b):=r in
 if N.eqb (N.land y u) v then negb (N.eqb a b || N.eqb y a || N.eqb y b) else false.
Lemma reject_ok K y : existsb (reject y) (guards K)=blocked y K.
Proof.
 induction K as [|a K IH];auto.
 cbn [guards blocked]. rewrite existsb_app,IH. f_equal.
 clear IH. induction K as [|b K IH];auto.
 cbn [map existsb]. rewrite IH;reflexivity.
Qed.
Fixpoint fast P rows r (next:finish) (lo:N) (K:list N) n :=
 match r with
 | 0=>next K n
 | S m=>let g:=guards K in
    forallb (fun q=>let '(y,t):=q in
    if N.ltb lo y then
      if existsb (reject y) g then true else fast P rows m next y (y::K) t
    else true) (lookup P rows n)
 end.
Definition quick P r next : finish := fast P (cache P) r next 0%N.
Lemma fast_ok P r next lo K n :
 fast P (cache P) r next lo K n=expand_slot P r next lo K n.
Proof.
 revert lo K n. induction r as [|r IH];intros;auto.
 cbn [fast expand_slot]. rewrite lookup_ok.
 induction (offers P n) as [|[y t] L T];auto.
 cbn [forallb]. rewrite T,reject_ok,IH;reflexivity.
Qed.
Lemma quick_complete L D P r S f : Regular 3 L -> ready L D P S -> length S=r ->
 continues L D f -> continues L D (quick P r f).
Proof.
 intros U H A C E K I N T. unfold quick. rewrite fast_ok.
 exact (run_complete _ _ _ _ _ _ U H A C E K I N T).
Qed.
