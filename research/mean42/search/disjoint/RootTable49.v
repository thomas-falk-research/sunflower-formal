(** Further reduce the equality case in Graph50 to explicit shapes.
    The four singleton counts are followed by the six pair counts
    ab, ac, ad, bc, bd, cd. No exterior identities are fixed here. *)
Require Export Graph50.
Import ListNotations. Local Open Scope nat_scope.

Definition shapes49 := [
 ([6;6;10;10],cnt 3 2 2 2 2 2);
 ([6;6;10;10],cnt 3 3 3 3 3 0);
 ([7;7;10;10],cnt 1 2 2 2 2 2);
 ([7;7;10;10],cnt 2 2 2 2 2 2);
 ([7;7;10;10],cnt 3 2 2 2 2 2);
 ([7;8;10;10],cnt 2 2 2 1 2 2);
 ([7;8;10;10],cnt 2 2 2 2 2 1);
 ([7;8;10;10],cnt 2 2 2 2 2 2);
 ([8;8;10;10],cnt 1 2 2 2 2 2);
 ([8;8;10;10],cnt 2 1 2 2 2 2);
 ([8;8;10;10],cnt 2 2 2 2 2 1);
 ([8;8;10;10],cnt 2 2 2 2 2 2);
 ([8;9;9;10],cnt 1 2 2 2 2 2);
 ([8;9;10;10],cnt 2 0 2 2 2 2);
 ([8;9;10;10],cnt 3 0 3 3 0 3);
 ([9;9;9;9],cnt 1 2 2 2 2 2);
 ([9;9;9;9],cnt 2 2 2 2 2 2);
 ([9;9;9;10],cnt 0 3 3 3 3 0);
 ([9;9;9;10],cnt 1 1 2 1 2 2);
 ([9;9;9;10],cnt 1 1 2 2 1 1);
 ([9;9;9;10],cnt 1 1 2 2 2 2)].
Definition eq6_49 p q :=
 (i p=?i q) && (j p=?j q) && (Profiles.k p=?Profiles.k q) &&
 (Profiles.l p=?Profiles.l q) && (Profiles.u p=?Profiles.u q) && (v p=?v q).
Definition list_eq_dec49 (a b:list nat) := if list_eq_dec Nat.eq_dec a b then true else false.
Definition match49 a b c d p :=
 existsb (fun x=>list_eq_dec49 [a;b;c;d] (fst x) && eq6_49 p (snd x)) shapes49.
Definition top49 := either final_test (any_order match49).
Lemma table49 : high_scores top49 49 Profiles.codes Profiles.tuples=true.
Proof. vm_compute;reflexivity. Qed.
