Require Export QuadBase.
Import ListNotations. Local Open Scope nat_scope.

(** All weights are binary integers. The bonus list is compressed too. *)
Definition weighted := (fee6 * Z)%type.
Definition rebate := (row * Z)%type.
Definition qvalid W L (z:weighted) := (0 <=? snd z)%Z && valid6 W L (fst z).
Definition qplanted L (z:rebate) := (0 <=? snd z)%Z && seedb L (fst z).
Local Open Scope Z_scope.
Definition ceiling4 (fees:list weighted) :=
 tally (fun z=>snd z * Z.of_nat (worth6 (fst z))) fees.
Definition bills (fees:list weighted) q :=
 tally (fun z=> if pay6 (fst z) q then snd z else 0) fees.
Definition surplus (bonus:list rebate) q :=
 tally (fun z=>if containsb (fst z) q then snd z else 0) bonus.

Lemma due_count {X} (p:X->bool) m L :
 tally (fun x=>if p x then m else 0) L = m * mass (filter p L).
Proof.
 rewrite <- counted. induction L as [|x l IH];cbn [tally];[lia|].
 rewrite IH;unfold Pentagon.bit;destruct (p x);ring.
Qed.
Lemma bills_upper avoid F g W L fees : numbered_for avoid F g W L ->
 forallb (qvalid W L) fees=true ->
 tally (fun r=>bills fees (pull g r W)) F <= ceiling4 fees.
Proof.
 intro K. unfold bills,ceiling4.
 induction fees as [|[p m] t IH];intros J.
 - cbn [tally];rewrite linear_const;lia.
 - cbn [forallb] in J;unfold qvalid in J;rewrite !andb_true_iff,Z.leb_le in J.
   cbn [fst snd] in J;destruct J as ((U&P)&B);specialize (IH B).
   cbn [tally fst snd];rewrite linear_add,due_count.
   apply Z.add_le_mono;auto. apply Z.mul_le_mono_nonneg_l;auto.
   apply Nat2Z.inj_le. exact (PaySix.fee_bound _ _ _ _ _ K P).
Qed.
Lemma surplus_lower avoid F g W L bonus : numbered_for avoid F g W L ->
 forallb (qplanted L) bonus=true ->
 tally snd bonus <= tally (fun r=>surplus bonus (pull g r W)) F.
Proof.
 intro K. unfold surplus.
 induction bonus as [|[p m] t IH];intros J.
 - cbn [tally];rewrite linear_const;lia.
 - cbn [forallb] in J;unfold qplanted in J;rewrite !andb_true_iff,Z.leb_le,seedb_spec in J.
   cbn [fst snd] in J;destruct J as ((U&P)&B);specialize (IH B).
   cbn [tally fst snd];rewrite linear_add,due_count.
   apply Z.add_le_mono;auto.
   pose proof (bonus_lower _ _ _ _ _ K P) as A.
   unfold earns6 in A;cbn [pay6] in A.
   unfold mass;nia.
Qed.

Record bid := Bid {
 extras : Family;
 more : nat;
 charges : list weighted;
 refunds : list rebate;
 unit4 : Z;
 tests2 : list (row*row);
 tests4 : list Family;
 uses : list (row * row * N)
}.

Definition verify_use db n L (z:row * row * N) :=
 let t:=fst (fst z) in
 cg_nodupb t && lookup_move db (pivot_row n t::L) (snd (fst z)) (snd z).

Definition test_pair L q (ab:row*row) :=
 if seedb L (fst ab) && seedb L (snd ab) then two6 (fst ab) (snd ab) q else true.

Definition qpass avoid L b q :=
 if unit4 b + surplus (refunds b) q <=? bills (charges b) q then true
 else if forallb (test_pair L q) (tests2 b) then
   if forallb (@four6 avoid L q) (tests4 b)
   then existsb (fun z=>seteqf q (fst (fst z))) (uses b)
   else true
 else true.

Definition pair_fn L (p:row*row) : row -> bool :=
 if seedb L (fst p) && seedb L (snd p) then two6 (fst p) (snd p) else fun _=>true.
Definition path_fn avoid L t : row -> bool := match t with
 | [a;b;c;d] => if forallb (seedb L) t then @screened_path avoid a b c d else fun _=>true
 | _=>fun _=>true end.
Definition compiled_pass avoid L b :=
 let two:=map (pair_fn L) (tests2 b) in let four:=map (path_fn avoid L) (tests4 b) in
 fun q=> if unit4 b + surplus (refunds b) q <=? bills (charges b) q then true
 else if forallb (fun f=>f q) two then
   if forallb (fun f=>f q) four
   then existsb (fun z=>seteqf q (fst (fst z))) (uses b)
   else true
 else true.
Lemma check_map {X} (g:X->row->bool) h q l :
 (forall p,g p q=h p) -> forallb (fun f=>f q) (map g l)=forallb h l.
Proof. intros E;induction l;cbn [map forallb];auto. rewrite E,IHl;auto. Qed.
Lemma compiled_spec avoid L b q : compiled_pass avoid L b q=qpass avoid L b q.
Proof.
 unfold compiled_pass,qpass. rewrite (check_map _ (test_pair L q)),(check_map _ (@four6 avoid L q));auto.
 - intros [|a [|c [|d [|e [|f t]]]]];try reflexivity.
   unfold path_fn,four6;destruct (forallb _ _);auto.
 - intro;unfold test_pair,pair_fn;destruct (_ && _);auto.
Qed.
Definition check_bid c D db b :=
 let n:=(prefix c+more b)%nat in let L:=planted c++extras b in
 fits n L && forallb (qvalid (seq 0 n) L) (charges b) &&
 forallb (qplanted L) (refunds b) &&
 (ceiling4 (charges b) <? unit4 b*69 + tally snd (refunds b)) &&
 forallb (verify_use db n L) (uses b) &&
 forallb (compiled_pass (excluded c) L b) (widen (prefix c) (more b) D).

Lemma verify_use_sound avoid db n L F g r z :
 length F=69%nat -> denials avoid db ->
 numbered_for avoid F g (seq 0 n) L -> In r F ->
 verify_use db n L z=true -> seteqf (pull g r (seq 0 n)) (fst (fst z))=true -> False.
Proof.
 intros M D K I V E. unfold verify_use in V;apply andb_true_iff in V as (A&B).
 apply nodupb_NoDup in A. apply seteqf_correct in E.
 destruct (as_label g n (proj1 (proj2 (proj2 (proj2 K))))) as (H&Y&G).
 subst n. destruct (add_numbers6 _ _ _ _ _ _ K G I E A) as (X&f&O&P&T).
 rewrite O in T. exact (lookup_denied _ _ _ _ _ D B F f _ M T).
Qed.
Lemma qpass_sound avoid db n L F g r b :
 length F=69%nat -> denials avoid db ->
 numbered_for avoid F g (seq 0 n) L -> In r F ->
 forallb (verify_use db n L) (uses b)=true ->
 qpass avoid L b (pull g r (seq 0 n))=true ->
 unit4 b+surplus (refunds b) (pull g r (seq 0 n)) <= bills (charges b) (pull g r (seq 0 n)).
Proof.
 intros M D K I V. unfold qpass. rewrite <- Z.leb_le.
 destruct (_ <=? _) eqn:J;[auto|].
 assert (P:forallb (test_pair L (pull g r (seq 0 n))) (tests2 b)=true).
 { apply forallb_forall;intros [a d] T. unfold test_pair.
   destruct (_ && _) eqn:B;auto.
   rewrite andb_true_iff,!seedb_spec in B. apply (two_ok _ _ _ _ _ _ _ K);tauto. }
 pose proof (all6_sound _ _ _ _ (tests4 b) _ K I) as A.
 apply andb_true_iff in A as [_ A]. rewrite P,A.
 intro E;apply existsb_exists in E as (z&T&E).
 rewrite forallb_forall in V;exfalso;eapply verify_use_sound;[exact M|exact D|exact K|exact I|apply V,T|exact E].
Qed.
Theorem bid_sound c db b : ready c -> denials (excluded c) db ->
 check_bid c (traces c) db b=true -> denied (excluded c) (planted c++extras b).
Proof.
 intros A V. unfold check_bid;rewrite !andb_true_iff,Z.ltb_lt.
 intros (((((Y&P)&B)&N)&T)&S) F g W M K.
 pose proof (set_range _ _ _ _ _ _ K Y) as G.
 set (p:=fun r=>pull g r (seq 0 (prefix c + more b))).
 assert (J:tally (fun r=> unit4 b+surplus (refunds b) (p r)) F <=
           tally (fun r=> bills (charges b) (p r)) F).
 { apply sum_lte;intros r R;unfold p. apply (qpass_sound _ _ _ _ _ _ _ _ M V G R T).
   rewrite forallb_forall in S;rewrite <- compiled_spec;apply S;apply (widen_in _ _ _ _ _ _ A M G R). }
 rewrite linear_add,linear_const in J;unfold p in J.
 pose proof (bills_upper _ _ _ _ _ _ G P);pose proof (surplus_lower _ _ _ _ _ _ G B).
 unfold mass in J;rewrite M in J;lia.
Qed.

Definition batch4 c db jobs := forallb (check_bid c (traces c) db) jobs.
Definition result4 c jobs := map (fun b=>planted c++extras b) jobs.
Theorem batch4_sound c db jobs : ready c -> denials (excluded c) db ->
 batch4 c db jobs=true -> denials (excluded c) (result4 c jobs).
Proof.
 intros A V. unfold batch4;rewrite forallb_forall;intros H L I.
 apply in_map_iff in I as (b&<-&J);apply (bid_sound _ _ _ A V (H _ J)).
Qed.
Theorem denials_join avoid x y : denials avoid x -> denials avoid y -> denials avoid (x++y).
Proof. intros A B L I;apply in_app_iff in I as [I|I];auto. Qed.
Lemma denials_nil avoid : denials avoid [].
Proof. intros L []. Qed.
