Require Export NumberSix ScreenSix.
Import ListNotations. Local Open Scope nat_scope.
Section Indexed.
Context {avoid : Family}.
Lemma add_numbers6 F H g L r t : numbered_for avoid F g (seq 0 (length H)) L ->
 label6 H g -> In r F -> SetEq (pull g r (seq 0 (length H))) t -> NoDup t ->
 exists X f, length X=4-length t /\ label6 (H++X) f /\
 numbered_for avoid F f (seq 0 (length H+length X)) ((t++seq (length H) (length X))::L).
Proof.
 intros (U&N&D&(h&J)&S) G R E K.
 destruct (member_size _ _ U _ R) as (M&V).
 pose proof (numbers6 _ _ G) as B.
 assert (A:NoDup H) by (rewrite <- B;apply (rmap_NoDup _ _ J),seq_NoDup).
 assert (I:incl t (seq 0 (length H))).
 { intros z Z;apply (proj2 E),ipull in Z;tauto. }
 assert (Y:SetEq (inter H r) (rmap g t)).
 { eapply SetEq_trans;[apply (project_core _ _ _ _ _ _ J (incl_refl _) ltac:(rewrite B;apply SetEq_refl))|].
   apply SetEq_map,equiv;intro z;rewrite in_inter_iff,(proj1 (equiv _ _) E);split;[tauto|auto]. }
 set (X:=setminus r H).
 assert (NX:NoDup X) by (apply NoDup_filter,V).
 assert (LX:length X=4-length t).
 { pose proof (same_len _ _ (@inter_NoDup _ _ A) (rmap_NoDup _ _ J _ K) (proj1 (equiv _ _) Y)) as Q.
   unfold rmap in Q;rewrite map_length in Q. pose proof (split_len r H).
   pose proof (same_len _ _ (@inter_NoDup _ H V) (@inter_NoDup _ r A) (proj1 (equiv _ _) (inter_comm_SetEq r H)));unfold X;lia. }
 assert (NXH:NoDup (H++X)).
 { apply cat_nodup;auto. intros x P Q;apply in_setminus_iff in Q;tauto. }
 destruct (number6 _ NXH) as (f&T). exists X,f;split;auto;split;auto.
 assert (Z:forall p,incl p (seq 0 (length H)) -> rmap f p=rmap g p).
 { intros p P;apply map_ext_in;intros i II;apply (sub_numbers6 _ _ _ _ G T),P,II. }
 assert (O:rmap f (seq (length H) (length X))=X).
 { pose proof (numbers6 _ _ T) as O;rewrite app_length,seq_app in O.
   unfold rmap in O;rewrite map_app in O;fold (rmap f (seq 0 (length H))) in O.
   rewrite (Z _ (incl_refl _)),B in O;apply app_inv_head in O;exact O. }
 split;auto;split;auto;split;[apply seq_NoDup|]. split;[apply T|].
 rewrite seq_app. intros p [<-|P].
 - split.
   + apply cat_nodup;auto;[apply seq_NoDup|].
     intros z W Q;apply I,in_seq in W;apply in_seq in Q;lia.
   + split;[apply incl_app;[intros z W;apply in_or_app;left;apply I;auto|apply incl_appr,incl_refl]|].
     exists r;split;auto. unfold rmap;rewrite map_app;fold (rmap f t) (rmap f (seq (length H) (length X))).
     rewrite (Z _ I),O. apply equiv;intro z;rewrite in_app_iff,<- (proj1 (equiv _ _) Y),in_inter_iff.
     unfold X;rewrite in_setminus_iff;destruct (in_dec Nat.eq_dec z H);tauto.
 - destruct (S _ P) as (W&C&Q);rewrite (Z _ C);split;auto;split;auto;apply incl_appl,C.
Qed.
End Indexed.
