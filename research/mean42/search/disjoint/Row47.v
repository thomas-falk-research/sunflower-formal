Require Export FortySeven.
Import ListNotations. Local Open Scope nat_scope.
Definition extra_at x y (b:bool) := if Nat.eq_dec y x then (if b then 1 else 0) else 0.
Lemma one_bonus B a b c d x m : Frame B a b c d -> In x B ->
 extra_at x a (0<?m)+extra_at x b (1<?m)+extra_at x c (2<?m)+extra_at x d (3<?m)
 <= (if 0<?m then 1 else 0).
Proof.
 intros J K. frame_split J. apply inside in K. unfold extra_at.
 destruct m as [|m];[repeat destruct Nat.eq_dec;reflexivity|].
 change (0<?S m) with true. destruct K as [<-|[<-|[<-|<-]]];
 repeat destruct Nat.eq_dec;try congruence;
 repeat match goal with |- context [if ?b then _ else _]=>destruct b end;lia.
Qed.
Theorem row47 F B : Regular 4 F -> In B F -> limited F B -> length (Meeting B F)<=47.
Proof.
 intros U I (x&X&Y).
 destruct (ordered_frame _ _ U I) as (a&b&c&d&m&H&P&O&L).
 destruct (canon (raw F B a b c d)) as (f&N&K).
 pose proof (total47_bound _ _ _ (get_compatible _ _ _ _ _ _ _ _ U I H O L N K)) as T.
 destruct (recover _ _ _ _ _ _ _ U I H N) as (KA&KB&KC&KD&E).
 pose proof (one_bonus _ _ _ _ _ x m H X) as Q.
 unfold extra_at in Q. unfold total47 in T. rewrite KA,KB,KC,KD in T. rewrite E.
 destruct O as (M1&M2&M3&M4).
 rewrite M1,M2,M3,M4 in T,Q.
 frame_split H.
 pose proof (inc47 _ _ x a U I ltac:(apply inside;auto) (Y a ltac:(apply inside;auto))).
 pose proof (inc47 _ _ x b U I ltac:(apply inside;auto) (Y b ltac:(apply inside;auto))).
 pose proof (inc47 _ _ x c U I ltac:(apply inside;auto) (Y c ltac:(apply inside;auto))).
 pose proof (inc47 _ _ x d U I ltac:(apply inside;auto) (Y d ltac:(apply inside;auto))). lia.
Qed.
