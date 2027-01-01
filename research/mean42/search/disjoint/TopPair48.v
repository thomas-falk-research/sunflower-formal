(** Meeting 48. Most records use the pair test. Fourteen exceptional
    count shapes require the exterior search. *)
Require Export SeventyFive.
Import ListNotations. Local Open Scope nat_scope.

Definition shapes48 := [
([5;5;10;10],cnt 3 2 2 2 2 2);
 ([5;5;10;10],cnt 3 3 3 3 3 0);
 ([6;6;6;10],cnt 3 3 2 3 2 2);
 ([6;6;8;10],cnt 3 2 2 2 2 2);
 ([6;6;8;10],cnt 3 3 3 3 3 0);
 ([7;7;8;10],cnt 1 2 2 2 2 2);
 ([7;7;8;10],cnt 2 2 2 2 2 2);
 ([7;7;8;10],cnt 3 2 2 2 2 2);
 ([7;8;8;10],cnt 2 2 2 1 2 2);
 ([7;8;8;10],cnt 2 2 2 2 1 2);
 ([7;8;8;10],cnt 2 2 2 2 2 2);
 ([8;8;8;10],cnt 1 2 2 2 2 2);
 ([8;8;8;10],cnt 2 2 1 2 2 2);
 ([8;8;8;10],cnt 2 2 2 2 2 2)].
Definition match48 a b c d p :=
 existsb (fun x=>list_eq_dec49 [a;b;c;d] (fst x) && eq6_49 p (snd x)) shapes48.
Definition need48 a b := if a+b=?20 then 13 else if a+b=?19 then 14 else 15.
Definition two_big48 (a b c d:nat) p :=
 (9<=?a)&&(a<=?b)&&(b<=?10)&&(6<=?c)&&(need48 a b<=?c+d+Profiles.v p).
Definition policy48 := any_order (either two_big48 match48).
Lemma sizes_table48 : high_scores policy48 47 Profiles.codes Profiles.tuples=true.
Proof. vm_compute;reflexivity. Qed.
