Require Export Seven69 SixChoice.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Theorem six_from_seven F : Regular 4 F -> length F=69 -> seven_types F -> six_types F.
Proof.
 intros U L (a&b&c&d&e&P&(r&[J|J]&K)&V).
 - subst r. destruct (orbit11222 _ _ _ _ _ _ U L P K) as (s&t&u&v&w&Q&T).
   exists s,t,u,v,w;split;auto;split;auto;intros R I;apply (trace _ _ _ _ _ _ _ U Q I).
 - exists a,b,c,d,e;split;auto;split;auto;exists r;auto.
Qed.
Theorem six69 F : Regular 4 F -> length F=69 ->
 six_types F /\ forall r,In r F -> 19<=num r F<=34.
Proof.
 intros U L. destruct (seven69 F U L) as (P&J);split;auto;apply six_from_seven;auto.
Qed.
Theorem via_six :
 (forall F,Regular 4 F -> length F=69 -> six_types F ->
   (forall r,In r F -> 19<=num r F<=34) -> False) -> GAtMost 4 68.
Proof.
 intro H;apply via_seven. intros F U L A D;exact (H F U L (six_from_seven _ U L A) D).
Qed.
