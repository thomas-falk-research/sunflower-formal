(** Only row members and the points replacing them can affect the fee
    for a particular ordering. The whole-link audit still uses all marks. *)
Require Export MaskMark.
Import ListNotations.
Definition reach D A :=
 match A with
 | [b;c;d]=> A ++ ink D A [c;d] ++ ink D A [b;d] ++ ink D A [b;c]
 | _=>A
 end.
Definition both D A B := nodup Nat.eq_dec (reach D A ++ reach D B).
Lemma use_ink D A T : incl (ink D A T) (points D).
Proof.
 unfold ink. destruct (cell D A T) as [|B L] eqn:E;[intros i P;contradiction|].
 assert (K:In B (cell D A T)) by (rewrite E;left;auto).
 apply cell_in in K. intros i J. cbn [map hd] in J. apply in_setminus_iff in J.
 apply in_points. exists B;tauto.
Qed.
Lemma reach_inside D A : In A D -> incl (reach D A) (points D).
Proof.
 intro J. assert (I:incl A (points D)) by (intros x X;apply in_points;exists A;auto).
 destruct A as [|b [|c [|d [|e P]]]];try exact I.
 unfold reach. intros x X. rewrite !in_app_iff in X.
 destruct X as [X|[X|[X|X]]];[apply I|eapply use_ink|eapply use_ink|eapply use_ink];exact X.
Qed.
Lemma reach_left D A B : incl (reach D A) (both D A B).
Proof. intros i J. unfold both. rewrite nodup_In,in_app_iff;auto. Qed.
Lemma reach_right D A B : incl (reach D B) (both D A B).
Proof. intros i J. unfold both. rewrite nodup_In,in_app_iff;auto. Qed.
Lemma stamp_on T f g : (forall x,In x T->f x=g x) ->
 stamp f (rowmask T)=stamp g (rowmask T).
Proof.
 intro H. rewrite !stamp_mask. apply boolProp. rewrite !existsb_exists.
 split;intros [x [P Q]];exists x;rewrite (H _ P) in *;auto.
Qed.
