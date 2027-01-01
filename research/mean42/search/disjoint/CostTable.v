(** The five simultaneous path decisions at order 78. *)
From Coq Require Import List Bool ZArith Lia.
Import ListNotations. Local Open Scope Z_scope.

Definition depth78 p l :=
 let r:=if l<=?3 then 2 else 3 in
 if 11+3*r<=?p then 3 else if 11+2*r<=?p then 2 else if 11+r<=?p then 1 else 0.
Definition price78 p b l h :=
 let k:=depth78 p l in
 if (h<=?k) || ((11+2*h<=?p) && (4*h<?p) && (3*l<?b)) then 999
 else p-10+(b-11)*(k+1).
Definition ways78 a b c d e :=
 if (11<=?a) && (11<=?b) && (11<=?c) && (11<=?d)
 then [(price78 a c (c+d-28) (e+a-28),0);(0,price78 d b (a+b-28) (d+e-28))]
 else [(0,0)].
Definition possible78 a b c d e r s t u v :=
 (2340+2*(r+s+t+u+v)<=?a*(c+d)+b*(d+e)+c*(e+a)+d*(a+b)+e*(b+c)) &&
 (r+u<=?a*(c+d-28)) && (s+v<=?b*(d+e-28)) && (t+r<=?c*(e+a-28)) &&
 (u+s<=?d*(a+b-28)) && (v+t<=?e*(b+c-28)).
Definition viable78 a b c d e :=
 existsb (fun i=>existsb (fun j=>existsb (fun k=>existsb (fun m=>existsb (fun n=>
 possible78 a b c d e (Z.max (fst i) (snd n)) (Z.max (fst j) (snd i))
   (Z.max (fst k) (snd j)) (Z.max (fst m) (snd k)) (Z.max (fst n) (snd m)))
 (ways78 e a b c d)) (ways78 d e a b c)) (ways78 c d e a b)) (ways78 b c d e a)) (ways78 a b c d e).
Definition last78 a b c d e :=
 (a=?10) && (b=?18) && (c=?16) && (d=?12) && (e=?22).
Definition ends78 a b c d e := last78 a b c d e || last78 a e d c b.
Definition cases78 a b c d e :=
 ends78 a b c d e || ends78 b c d e a || ends78 c d e a b || ends78 d e a b c || ends78 e a b c d.
Definition check78 x y z t u :=
 if x+y+z+t+u=?156 then
 let a:=78-u-y in let b:=78-x-z in let c:=78-y-t in let d:=78-z-u in let e:=78-t-x in
 if viable78 a b c d e then cases78 a b c d e else true
 else true.
Definition span78 := [28;29;30;31;32;33;34].
Lemma table78 :
 forallb (fun x=>forallb (fun y=>forallb (fun z=>forallb (fun t=>
 forallb (check78 x y z t) span78) span78) span78) span78) span78=true.
Proof. vm_compute. reflexivity. Qed.
Lemma span78_in x : 28<=x<=34 -> In x span78.
Proof. unfold span78;cbn [In];lia. Qed.
Lemma five78 a b c d e : a+b+c+d+e=78 ->
 28<=c+d<=34 -> 28<=d+e<=34 -> 28<=e+a<=34 -> 28<=a+b<=34 -> 28<=b+c<=34 ->
 viable78 a b c d e=true -> cases78 a b c d e=true.
Proof.
 intros U X Y Z T R P. pose proof table78 as K.
 apply forallb_forall with (x:=c+d) in K;[|apply span78_in;lia].
 apply forallb_forall with (x:=d+e) in K;[|apply span78_in;lia].
 apply forallb_forall with (x:=e+a) in K;[|apply span78_in;lia].
 apply forallb_forall with (x:=a+b) in K;[|apply span78_in;lia].
 apply forallb_forall with (x:=b+c) in K;[|apply span78_in;lia].
 unfold check78 in K. assert (S:(c+d+(d+e)+(e+a)+(a+b)+(b+c)=?156)=true) by (apply Z.eqb_eq;lia). rewrite S in K.
 replace (78-(b+c)-(d+e)) with a in K by lia.
 replace (78-(c+d)-(e+a)) with b in K by lia.
 replace (78-(d+e)-(a+b)) with c in K by lia.
 replace (78-(e+a)-(b+c)) with d in K by lia.
 replace (78-(a+b)-(c+d)) with e in K by lia.
 rewrite P in K;exact K.
Qed.
