(** Split status on the vertices that replace a row member. *)
Require Export TriBook.
Import ListNotations.

Definition stamp (f:nat->bool) (z:N) := existsb f (bits z).
Lemma stamp_zero f : stamp f 0%N=false.
Proof. reflexivity. Qed.
Lemma stamp_mask f T : stamp f (rowmask T)=existsb f T.
Proof.
 unfold stamp. apply boolProp. rewrite !existsb_exists.
 destruct (bits_seteq T) as [H K]. split;intros [i [J V]];exists i;auto.
Qed.
Lemma stamp_map g h (Z:forall x:nat,g(h x)=x) f T :
 stamp (fun i=>f (g i)) (rowmask (rmap h T))=stamp f (rowmask T).
Proof.
 rewrite !stamp_mask. unfold rmap. induction T as [|x T E];auto.
 cbn. rewrite Z,E. reflexivity.
Qed.
Lemma stamp_agree D R T f g : (forall x,In x (points D)->f x=g x) ->
 stamp f (rowmask (ink D R T))=stamp g (rowmask (ink D R T)).
Proof.
 intros E. rewrite !stamp_mask. unfold ink.
 destruct (cell D R T) as [|A L] eqn:C;[reflexivity|].
 cbn [map hd]. assert (J:In A (cell D R T)) by (rewrite C;auto with datatypes).
 apply cell_in in J. apply boolProp. rewrite !existsb_exists.
 assert (H:forall x,In x (setminus A R)->f x=g x).
 { intros x I. apply in_setminus_iff in I. apply E,in_points. exists A;tauto. }
 split;intros [x [P Q]];exists x;rewrite (H _ P) in *;auto.
Qed.

(** A palette is a single function of the replacement mask. Thus two
    equal masks cannot receive different statuses. *)
Fixpoint dyes (l:list N) : list (N->bool) :=
 match l with
 | []=>[fun _=>false]
 | x::xs=>flat_map (fun f=>[f;fun y=>N.eqb x y || f y]) (dyes xs)
 end.
Definition pigments z :=
 nodup N.eq_dec (filter ne0 [za z;zb z;zc z;zd z]).
Lemma dyes_cover l u : exists f, In f (dyes l) /\
 forall a, f a = if in_dec N.eq_dec a l then u a else false.
Proof.
 induction l as [|a l [f [I E]]].
 - exists (fun _=>false). split;[left;auto|auto].
 - destruct (u a) eqn:V.
   + exists (fun y=>N.eqb a y || f y). split.
     * cbn [dyes]. apply in_flat_map. exists f;split;auto with datatypes.
     * intro b. rewrite E. destruct (N.eqb_spec a b);repeat destruct in_dec;subst;cbn in *;intuition congruence.
   + exists f. split.
     * cbn [dyes]. apply in_flat_map. exists f;split;auto with datatypes.
     * intro b. rewrite E. repeat destruct in_dec;cbn in *;intuition congruence.
Qed.
Lemma legal_dye z u : u 0%N=false -> exists f, In f (dyes (pigments z)) /\
 f (za z)=u (za z) /\ f (zb z)=u (zb z) /\ f (zc z)=u (zc z) /\ f (zd z)=u (zd z).
Proof.
 intro V. destruct (dyes_cover (pigments z) u) as [f [I E]].
 exists f. split;auto.
 assert (G:forall a, In a [za z;zb z;zc z;zd z]->f a=u a).
 { intros a H. rewrite E. destruct in_dec;auto.
   destruct (N.eq_dec a 0) as [->|K];auto. exfalso. apply n.
   unfold pigments. rewrite nodup_In,filter_In. split;auto.
   unfold ne0. rewrite negb_true_iff,N.eqb_neq;auto. }
 repeat split;apply G;cbn;auto.
Qed.
Lemma lift_dye z g u : Inj g -> u 0%N=false -> exists v, v 0%N=false /\
 v (g (za z))=u (za z) /\ v (g (zb z))=u (zb z) /\ v (g (zc z))=u (zc z) /\ v (g (zd z))=u (zd z).
Proof.
 intros G Z. exists (fun a=>if N.eqb a (g (za z)) then u (za z) else
   if N.eqb a (g (zb z)) then u (zb z) else if N.eqb a (g (zc z)) then u (zc z) else
   if N.eqb a (g (zd z)) then u (zd z) else false).
 split.
 - rewrite <- (proj1 G),!(paint_eq g G). repeat match goal with |- context [N.eqb ?a ?b] => destruct (N.eqb_spec a b) end;congruence.
 - rewrite !(paint_eq g G),!N.eqb_refl. repeat split;repeat match goal with |- context [N.eqb ?a ?b] => destruct (N.eqb_spec a b) end;congruence.
Qed.
