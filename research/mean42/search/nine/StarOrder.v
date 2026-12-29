Require Export StarDefs.
Import ListNotations. Local Open Scope nat_scope.

Definition local15 F R x :=
 match strip x (TriOrder.ordered F R) with
 | [b;c;d]=>fee15 (pigment F R b) (pigment F R c) (pigment F R d)
                 (pair F R x b) (pair F R x c) (pair F R x d)
 | _=>12400%Z
 end.
Definition charge F R x :=
 let d:=length (starF x F) in
 if d<=?13 then 142%Z else if d<=?14 then 96%Z else
 if d<=?15 then local15 F R x else 20%Z.

Lemma charge_floor F R x : (16<=charge F R x)%Z.
Proof.
 unfold charge,local15. repeat destruct (_<=?_);try lia.
 destruct (strip x (TriOrder.ordered F R)) as [|a [|b [|c [|d t]]]];try lia.
 apply Z.le_max_l.
Qed.
Lemma actual_star_estimate F R x a b c : Regular 4 F -> in_band F -> In R F ->
 Frame R x a b c -> splitb F x=false -> strip x (TriOrder.ordered F R)=[a;b;c] ->
 (estimate (low_at F x) (k F R x) (splitb F a) (splitb F b) (splitb F c)
   (pigment F R x) (pigment F R a) (pigment F R b) (pigment F R c)
   (pair F R x a) (pair F R x b) (pair F R x c) <= charge F R x)%Z.
Proof.
 intros G B I H E U. pose proof (actual_ceiling _ _ _ _ _ _ G B I H E) as P.
 frame_split H. assert (X:In x R) by (apply inside;auto).
 specialize (B x ltac:(apply in_points;exists R;auto)).
 unfold charge,local15,estimate,low_at. rewrite U,E. cbn [negb andb].
 unfold Energy.deg,mass in *.
 destruct (Z.ltb_spec (Z.of_nat (length (starF x F))) 16);
 repeat match goal with |- context [(?a<=? ?b)%nat] => destruct (Nat.leb_spec a b) end;lia.
Qed.
