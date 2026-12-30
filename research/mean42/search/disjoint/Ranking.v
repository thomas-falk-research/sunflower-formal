(** Check the high scores only, allowing all losses from the individual caps. *)
Require Export Permuter.
Import ListNotations. Local Open Scope nat_scope.

Definition quota (b:bool) k := if b then 10 else if 10<=?k then 6 else 7.
Definition loss_check (q:policy) lim z m p :=
 let a:=quota (0<?m) (ka z p) in let b:=quota (1<?m) (kb z p) in
 let c:=quota (2<?m) (kc z p) in let d:=quota (3<?m) (kd z p) in
 let start:=1+Profiles.pairs p+Profiles.tr z in
 let cut:=seq 0 (start+a+b+c+d-lim) in
 forallb (fun i=>forallb (fun j=>forallb (fun k=>forallb (fun l=>
   if lim <? start+(a-i)+(b-j)+(c-k)+(d-l)
   then q (a-i) (b-j) (c-k) (d-l) p else true) cut) cut) cut) cut.
Definition high_scores (q:policy) lim T P :=
 forallb (fun z=>forallb (fun m=>let valid:=allowed_counts T z m in
 forallb (fun p=>if valid p then
     if lim <? upper_row z m p then loss_check q lim z m p else true
     else true) P) (seq 0 5)) Profiles.labels.
Lemma quota_bound F R x : Regular 4 F -> In R F -> In x R ->
 s F R x<=quota (marked F R x) (k F R x).
Proof.
 intros U I J. pose proof (single_mark _ _ _ U I J) as B.
 unfold quota. destruct (marked F R x) eqn:N;auto. destruct (10<=?k F R x) eqn:K;auto.
 pose proof (local_link _ _ _ U I J) as [M [T _]]. apply Nat.leb_le in K.
 unfold marked in N;apply orb_false_iff in N as [N _];apply Nat.leb_gt in N;lia.
Qed.
Lemma loss_sound q lim z m p a b c d :
 a<=quota (0<?m) (ka z p) -> b<=quota (1<?m) (kb z p) ->
 c<=quota (2<?m) (kc z p) -> d<=quota (3<?m) (kd z p) ->
 loss_check q lim z m p=true -> q a b c d p=false ->
 1+Profiles.pairs p+Profiles.tr z+a+b+c+d<=lim.
Proof.
 intros A B C D L Q. destruct (le_dec (1+Profiles.pairs p+Profiles.tr z+a+b+c+d) lim) as [M|M];auto.
 unfold loss_check in L;cbv zeta in L.
 rewrite forallb_forall in L;specialize (L (quota (0<?m) (ka z p)-a) ltac:(apply in_seq;lia)).
 rewrite forallb_forall in L;specialize (L (quota (1<?m) (kb z p)-b) ltac:(apply in_seq;lia)).
 rewrite forallb_forall in L;specialize (L (quota (2<?m) (kc z p)-c) ltac:(apply in_seq;lia)).
 rewrite forallb_forall in L;specialize (L (quota (3<?m) (kd z p)-d) ltac:(apply in_seq;lia)).
 assert (K:forall r t:nat,t<=r -> r-(r-t)=t) by (intros;lia).
 rewrite (K _ _ A),(K _ _ B),(K _ _ C),(K _ _ D),Q in L.
 destruct (lim <? _) eqn:J;[discriminate|apply Nat.ltb_ge in J;lia].
Qed.
Lemma score_sound T P q lim : high_scores q lim T P=true ->
 forall z m p a b c d, In z Profiles.labels -> m<=4 -> In p P -> allowed_counts T z m p=true ->
 a<=quota (0<?m) (ka z p) -> b<=quota (1<?m) (kb z p) ->
 c<=quota (2<?m) (kc z p) -> d<=quota (3<?m) (kd z p) ->
 q a b c d p=false -> 1+Profiles.pairs p+Profiles.tr z+a+b+c+d<=lim.
Proof.
 unfold high_scores. intros H z m p a b c d J N V W A B C D Q.
 rewrite forallb_forall in H;specialize (H z J). rewrite forallb_forall in H.
 specialize (H m ltac:(apply in_seq;lia));cbv zeta in H;rewrite forallb_forall in H.
 specialize (H p V);rewrite W in H. destruct (lim <? upper_row z m p) eqn:U.
 - exact (loss_sound _ _ _ _ _ _ _ _ _ A B C D H Q).
 - apply Nat.ltb_ge in U. unfold upper_row in U.
   assert (R:forall (f:bool) k,quota f k <= if f then 10 else 7).
   { intros f k;unfold quota;destruct f,(10<=?k);lia. }
   pose proof (Nat.le_trans _ _ _ A (R _ _)) as T0.
   pose proof (Nat.le_trans _ _ _ B (R _ _)) as T1.
   pose proof (Nat.le_trans _ _ _ C (R _ _)) as T2.
   pose proof (Nat.le_trans _ _ _ D (R _ _)) as T3.
   destruct m as [|[|[|[|[|m]]]]];cbn [Nat.ltb Nat.leb] in T0,T1,T2,T3;lia.
Qed.
