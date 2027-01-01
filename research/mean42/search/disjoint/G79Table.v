(** Integer count for a five-cycle with cuts at indices 0,2,3.
    x,y,z,t,u are the five potential degrees, not row degrees. *)
From Coq Require Import List ZArith Lia Bool.
Import ListNotations. Local Open Scope Z_scope.

Definition span79 := [29;30;31;32;33;34].
Definition possible79 a b c d e :=
 let r:=a+c-21 in let s:=c+e-21 in let w:=d+a-21 in
 (2449+2*(r+s+w)<=?a*(c+d)+b*(d+e)+c*(e+a)+d*(a+b)+e*(b+c)) &&
 (r+w<=?a*(c+d-29)) && (r+s<=?c*(e+a-29)) &&
 (w<=?d*(a+b-29)) && (s<=?e*(b+c-29)).
Definition cases79 a b c d e :=
 ((a=?12) && (b=?18) && (c=?16) && (d=?14) && (e=?19)) ||
 ((a=?12) && (b=?18) && (c=?15) && (d=?15) && (e=?19)) ||
 ((a=?16) && (b=?18) && (c=?12) && (d=?19) && (e=?14)) ||
 ((a=?15) && (b=?18) && (c=?12) && (d=?19) && (e=?15)).
Definition check79 x y z t u :=
 if x+y+z+t+u=?158 then
 let a:=79-u-y in let b:=79-x-z in let c:=79-y-t in let d:=79-z-u in let e:=79-t-x in
 if possible79 a b c d e then cases79 a b c d e else true
 else true.
Lemma table79 :
 forallb (fun x=>forallb (fun y=>forallb (fun z=>forallb (fun t=>
 forallb (check79 x y z t) span79) span79) span79) span79) span79=true.
Proof. vm_compute. reflexivity. Qed.
Lemma span79_in x : 29<=x<=34 -> In x span79.
Proof. unfold span79;cbn [In];lia. Qed.
Lemma five79 a b c d e : a+b+c+d+e=79 ->
 29<=c+d<=34 -> 29<=d+e<=34 -> 29<=e+a<=34 -> 29<=a+b<=34 -> 29<=b+c<=34 ->
 possible79 a b c d e=true -> cases79 a b c d e=true.
Proof.
 intros U X Y Z T R P. pose proof table79 as K.
 apply forallb_forall with (x:=c+d) in K;[|apply span79_in;lia].
 apply forallb_forall with (x:=d+e) in K;[|apply span79_in;lia].
 apply forallb_forall with (x:=e+a) in K;[|apply span79_in;lia].
 apply forallb_forall with (x:=a+b) in K;[|apply span79_in;lia].
 apply forallb_forall with (x:=b+c) in K;[|apply span79_in;lia].
 unfold check79 in K. assert (S:(c+d+(d+e)+(e+a)+(a+b)+(b+c)=?158)=true) by (apply Z.eqb_eq;lia). rewrite S in K.
 replace (79-(b+c)-(d+e)) with a in K by lia.
 replace (79-(c+d)-(e+a)) with b in K by lia.
 replace (79-(d+e)-(a+b)) with c in K by lia.
 replace (79-(e+a)-(b+c)) with d in K by lia.
 replace (79-(a+b)-(c+d)) with e in K by lia.
 rewrite P in K;exact K.
Qed.

(** One directed path or its reflection. *)
Definition option79 a b c d r s := 12<=a /\ 14<=b /\ 14<=c /\ 11<=d /\ r<=c-9 /\ s<=b+d-25.
Lemma option_count79 a b c d e r j s w k :
 a+b+c+d+e=79 ->
 29<=c+d<=34 -> 29<=d+e<=34 -> 29<=e+a<=34 -> 29<=a+b<=34 -> 29<=b+c<=34 ->
 a+c-21<=r -> c+e-21<=s -> d+a-21<=w -> 0<=j -> 0<=k ->
 r+w<=a*(c+d-29) -> r+s<=c*(e+a-29) -> w+j<=d*(a+b-29) -> s+k<=e*(b+c-29) ->
 2449+2*(r+j+s+w+k)<=a*(c+d)+b*(d+e)+c*(e+a)+d*(a+b)+e*(b+c) ->
 option79 a b c d r j \/
 option79 c b a e r k.
Proof.
 intros L X Y Z T U R S W J K A C D E H.
 assert (P:possible79 a b c d e=true).
 { unfold possible79;rewrite !andb_true_iff,!Z.leb_le;lia. }
 pose proof (five79 _ _ _ _ _ L X Y Z T U P) as G.
 unfold cases79 in G;rewrite !orb_true_iff,!andb_true_iff,!Z.eqb_eq in G.
 unfold option79. destruct G as [[[G|G]|G]|G];
   destruct G as [[[[? ?] ?] ?] ?];subst a b c d e;lia.
Qed.

Lemma cover79 x y z t u : 0<=x \/ 0<=y -> 0<=y \/ 0<=z -> 0<=z \/ 0<=t ->
 0<=t \/ 0<=u -> 0<=u \/ 0<=x ->
 (0<=x /\ 0<=z /\ 0<=t) \/ (0<=y /\ 0<=t /\ 0<=u) \/
 (0<=z /\ 0<=u /\ 0<=x) \/ (0<=t /\ 0<=x /\ 0<=y) \/ (0<=u /\ 0<=y /\ 0<=z).
Proof. tauto. Qed.
