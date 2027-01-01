(** Size classification within the five-group case. Each entry is an
    ordered list. The second count takes the least base-35 encoding over
    the ten rotations and reflections of each entry. *)
Require Export Five77.
Import ListNotations. Local Open Scope Z_scope.

Definition span77 := [27;28;29;30;31;32;33;34].
Definition record77 x y z t u :=
 if x+y+z+t+u=?154 then
 let a:=77-u-y in let b:=77-x-z in let c:=77-y-t in let d:=77-z-u in let e:=77-t-x in
 if viable77 a b c d e then [[a;b;c;d;e]] else []
 else [].
Definition range5_77 (s:list Z) :=
 flat_map (fun x=>flat_map (fun y=>flat_map (fun z=>flat_map (fun t=>
 flat_map (record77 x y z t) s) s) s) s) s.
Definition profiles77 := range5_77 span77.

Definition score77 a b c d e := (((a*35+b)*35+c)*35+d)*35+e.
Definition least77 a b c d e :=
 Z.min (score77 a b c d e) (Z.min (score77 b c d e a) (Z.min (score77 c d e a b)
 (Z.min (score77 d e a b c) (score77 e a b c d)))).
Definition code77 v :=
 match v with
 | [a;b;c;d;e] => Z.min (least77 a b c d e) (least77 e d c b a)
 | _ => -1
 end.
Definition codes77 := nodup Z.eq_dec (map code77 profiles77).

Lemma counts77 : length profiles77=1250%nat /\ length codes77=133%nat.
Proof. vm_compute;split;reflexivity. Qed.

Lemma span77_in x : 27<=x<=34 -> In x span77.
Proof. unfold span77;cbn [In];lia. Qed.

Lemma entry77 s a b c d e : s=span77 -> a+b+c+d+e=77 ->
 27<=c+d<=34 -> 27<=d+e<=34 -> 27<=e+a<=34 -> 27<=a+b<=34 -> 27<=b+c<=34 ->
 viable77 a b c d e=true -> In [a;b;c;d;e] (range5_77 s).
Proof.
 intros S H X Y Z T U V. unfold range5_77.
 apply in_flat_map;exists (c+d);split;[rewrite S;apply span77_in;auto|].
 apply in_flat_map;exists (d+e);split;[rewrite S;apply span77_in;auto|].
 apply in_flat_map;exists (e+a);split;[rewrite S;apply span77_in;auto|].
 apply in_flat_map;exists (a+b);split;[rewrite S;apply span77_in;auto|].
 apply in_flat_map;exists (b+c);split;[rewrite S;apply span77_in;auto|].
 unfold record77.
 assert (K:c+d+(d+e)+(e+a)+(a+b)+(b+c)=154) by lia.
 rewrite K,Z.eqb_refl.
 replace (77-(b+c)-(d+e)) with a by lia.
 replace (77-(c+d)-(e+a)) with b by lia.
 replace (77-(d+e)-(a+b)) with c by lia.
 replace (77-(e+a)-(b+c)) with d by lia.
 replace (77-(a+b)-(c+d)) with e by lia.
 rewrite V;left;auto.
Qed.

Lemma code_mem77 v l : In v l -> In (code77 v) (nodup Z.eq_dec (map code77 l)).
Proof. intro;apply nodup_In,in_map;auto. Qed.

Theorem classify77 F A B C D E : Regular 4 F -> length F=77%nat ->
 five_groups F A B C D E ->
 let v:=[mass A;mass B;mass C;mass D;mass E] in
 In v profiles77 /\ In (code77 v) codes77.
Proof.
 intros U L W v.
 destruct (sizes77 _ _ _ _ _ _ (conj U L) W) as (H&X&Y&Z&T&G&V).
 pose proof (entry77 span77 _ _ _ _ _ eq_refl H X Y Z T G V) as R.
 split;[exact R|exact (code_mem77 v profiles77 R)].
Qed.
