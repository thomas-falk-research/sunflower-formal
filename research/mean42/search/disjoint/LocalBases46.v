(** Three small configurations. Each displayed row contains point zero
    and at least one other root point. No restriction on exterior support. *)
Require Export MixedCover46 RootPack49.
Import ListNotations. Local Open Scope nat_scope.
Definition local_bases46 : list (nat*Family) := [
 (10,[[0;1;7;8];[0;1;7;9];[0;1;8;9];[0;2;7;8];[0;2;7;9];[0;2;8;9];
      [0;3;4;5];[0;3;4;6]]);
 (7,[[0;2;5;6];[0;1;2;6];[0;3;4;5];[0;1;3;6];[0;2;3;4]]);
 (8,[[0;2;5;7];[0;2;6;7];[0;1;2;4];[0;3;5;7];[0;3;6;7];[0;1;3;4]])].
Definition check_base46 (v:nat*Family) :=
 let '(n,B):=v in
 (4<=?n) && mixed_test46 n B 0 4 5 6 &&
 forallb (fun b=>memb 0 b && existsb (fun x=>(0<?x)&&(x<?4)) b &&
   forallb (fun x=>x<?n) b) B.
Lemma bases_checked46 : forallb check_base46 local_bases46=true.
Proof. vm_compute;reflexivity. Qed.

Definition name46 L i := nth i L 0.
Lemma return46 L b : NoDup L -> (forall t,In t b -> t<length L) ->
 map (pack49 L) (map (name46 L) b)=b.
Proof.
 intros N H;rewrite map_map;apply map_same49.
 intros i I;apply pack_at49;auto.
Qed.

Theorem three_local_caps46 F R L n B :
 Regular 4 F -> NoDup L -> length L=n ->
 SetEq R (map (name46 L) root4) ->
 In (n,B) local_bases46 ->
 (forall b,In b B -> present F (map (name46 L) b)) ->
 s F R (name46 L 0)<=6.
Proof.
 intros U N M E I P. subst n.
 pose proof bases_checked46 as Z. rewrite forallb_forall in Z;specialize (Z _ I).
 cbn [check_base46] in Z;rewrite !andb_true_iff,Nat.leb_le in Z.
 destruct Z as ((D&T)&J);rewrite forallb_forall in J.
 pose proof (cancel49 L) as C.
 assert (R1:SetEq (rmap (pack49 L) R) root4).
 { pose proof (SetEq_map (pack49 L) _ _ E) as Q.
   rewrite return46 in Q;auto. intros x X;unfold root4 in X;cbn [In] in X;lia. }
 assert (K:based49 (rmapF (pack49 L) F) (length L) B).
 { intros b H;specialize (J b H).
   rewrite !andb_true_iff,memb_true_iff,existsb_exists,forallb_forall in J.
   destruct J as ((A&(x&X&Y))&Q);rewrite andb_true_iff,!Nat.ltb_lt in Y.
   assert (W:forall t,In t b -> t<length L) by (intros t e;apply Nat.ltb_lt,Q,e).
   split.
   - pose proof (map_present49 (pack49 L) _ _ (P b H)) as V.
     rewrite (return46 _ _ N W) in V;auto.
   - split;[exists 0,x;intuition lia|exact W]. }
 assert (A:In (name46 L 0) R).
 { apply E;apply in_map;unfold root4;left;auto. }
 rewrite <- (map_single49 _ _ C _ _ _ A).
 unfold name46;rewrite (pack_at49 _ 0 N ltac:(lia)).
 exact (mixed_sound46 _ _ _ _ _ _ _ _ (map_regular49 _ _ C _ U) R1 K T).
Qed.
