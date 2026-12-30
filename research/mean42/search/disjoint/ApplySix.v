Require Export PaySix.
Import ListNotations. Local Open Scope nat_scope.
Section Indexed.
Context {avoid : Family}.
Definition target12:=seq 0 12.
Definition four6 L q t := match t with
 | [a;b;c;d] => if forallb (seedb L) t then @screened_path avoid a b c d q else true
 | _=>true end.
Definition all6 L paths q :=
 forallb (fun p=>forallb (fun t=>two6 p t q) L) L && forallb (four6 L q) paths.
Lemma all6_sound F g W L paths r : numbered_for avoid F g W L -> In r F ->
 all6 L paths (pull g r W)=true.
Proof.
 intros H R;apply andb_true_iff;split;apply forallb_forall.
 - intros a A;apply forallb_forall;intros b B;exact (two_ok _ _ _ _ _ _ _ H A B R).
 - intros [|a [|b [|c [|d [|e l]]]]] I;try reflexivity.
   unfold four6. destruct (forallb _ _) eqn:E;auto.
   cbn [forallb] in E;rewrite !andb_true_iff,!seedb_spec in E.
   apply (chain_ok _ _ _ _ _ _ _ _ _ H);tauto.
Qed.
Definition hits_on base blocks q := existsb (fun t=>seteqf (inter base q) t) blocks.
Local Open Scope Z_scope.
Definition check_on base W L paths blocks fees bonus scale :=
 forallb (valid6 W L) fees && forallb (seedb L) bonus &&
 (total6 fees <? scale*69+mass bonus) &&
 forallb (fun q=> if (scale + cost6 (map Pass6 bonus) q <=? cost6 fees q)
  then true else if hits_on base blocks q then true else negb (all6 L paths q))
  (subs_le 4 W).
Lemma force_on base F g W L paths blocks fees bonus scale :
 numbered_for avoid F g W L -> length F=69%nat -> check_on base W L paths blocks fees bonus scale=true ->
 exists r,In r F /\ hits_on base blocks (pull g r W)=true.
Proof.
 intros H D M;unfold check_on in M;rewrite !andb_true_iff,Z.ltb_lt in M.
 destruct M as (((P&B)&N)&K).
 destruct (split_list F (fun r=>hits_on base blocks (pull g r W)=true)) as [R|R];auto.
 - intros r I;destruct (hits_on _ _ _);intuition discriminate.
 - exfalso.
   assert (J:tally (fun r=>scale+cost6 (map Pass6 bonus) (pull g r W)) F<=
     tally (fun r=>cost6 fees (pull g r W)) F).
   { apply sum_lte;intros r I.
     assert (G:In (pull g r W) (subs_le 4 W)).
     { destruct H as (U&_&T&(h&E)&_).
       destruct (member_size _ _ U _ I) as (L1&L2).
       apply filter_in_subs_le. rewrite <-L1,<-(map_length g).
       apply NoDup_incl_length;[apply (rmap_NoDup _ _ E),NoDup_filter,T|].
       intros z Y;apply in_map_iff in Y as (i&<-&Q);apply ipull in Q;tauto. }
     rewrite forallb_forall in K;specialize (K _ G).
     rewrite (all6_sound _ _ _ _ _ _ H I),(proj1 (Bool.not_true_iff_false _) (R _ I)) in K.
     apply Z.leb_le;destruct (_ <=? _) eqn:Y;auto. }
   rewrite linear_add,linear_const in J.
   pose proof (upper_six _ _ _ _ _ H P). pose proof (lower_six _ _ _ _ _ H B).
   unfold mass in *;rewrite D in J;lia.
Qed.
End Indexed.
Definition hits6 := hits_on target12.
Definition check6 := @check_on sixrep target12.
Lemma force6 F g W L paths blocks fees bonus scale :
 numbered F g W L -> length F=69%nat -> check6 W L paths blocks fees bonus scale=true ->
 exists r,In r F /\ hits6 blocks (pull g r W)=true.
Proof. exact (@force_on sixrep target12 F g W L paths blocks fees bonus scale). Qed.
