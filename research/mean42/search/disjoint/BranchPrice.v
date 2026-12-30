Require Export TraceDomain.
Import ListNotations. Local Open Scope nat_scope.

(** Each excluded preimage remembers the length of the prefix on which
    it was excluded. New exterior labels may not change this prefix. *)
Definition bans := list (nat * row).
Definition respects F g n (prior:bans) := forall m p, In (m,p) prior ->
 m<=n /\ forall r, In r F -> ~SetEq (pull g r (seq 0 m)) p.
Definition justified (prior:bans) q :=
 existsb (fun b=>seteqf (inter (seq 0 (fst b)) q) (snd b)) prior.

Lemma respects_more F g H X f prior :
 label6 H g -> label6 (H++X) f -> respects F g (length H) prior ->
 respects F f (length (H++X)) prior.
Proof.
 intros G J R m p I. destruct (R _ _ I) as (M&O);split;[rewrite app_length;lia|].
 intros r K E. apply (O _ K).
 eapply SetEq_trans;[|exact E];apply equiv;intro i;rewrite !ipull.
 destruct (in_dec_nat i (seq 0 m)) as [A|A];[|tauto].
 rewrite (sub_numbers6 _ _ _ _ G J i);[tauto|].
 apply in_seq in A;apply in_seq;lia.
Qed.
Lemma justify_hit F g n prior blocks :
 respects F g n prior -> forallb (justified prior) blocks=true ->
 forall r, In r F -> hits_on (seq 0 n) blocks (pull g r (seq 0 n))=true -> False.
Proof.
 intros R K r I T. destruct (unpack_hit _ _ _ T) as (q&Q&E).
 rewrite forallb_forall in K. specialize (K _ Q). apply existsb_exists in K as ([m p]&B&Z).
 cbn [fst snd] in Z. apply seteqf_correct in Z. destruct (R _ _ B) as (M&O).
 apply (O _ I). eapply SetEq_trans;[|exact Z];apply equiv;intro i.
 rewrite in_inter_iff,<-(proj1 (equiv _ _) E),in_inter_iff,!ipull.
 destruct (in_dec_nat i (seq 0 m)) as [A|A];[|tauto].
 assert (J:In i (seq 0 n)) by (apply in_seq in A;apply in_seq;lia);tauto.
Qed.

Inductive plan_cut :=
 | ClosePrice (blocks:Family) (paths:list Family) (fees:list fee6) (bonus:Family) (scale:Z)
 | TryTrace (t:row) (yes no:plan_cut).
Fixpoint plan_ok avoid n L prior plan := match plan with
 | ClosePrice blocks paths fees bonus scale =>
   forallb (justified prior) blocks &&
   @check_on avoid (seq 0 n) (seq 0 n) L paths blocks fees bonus scale
 | TryTrace t yes no =>
   cg_nodupb t &&
   plan_ok avoid (n+(4-length t)) (pivot_row n t::L) prior yes &&
   plan_ok avoid n L ((n,t)::prior) no
 end.

Local Opaque check_on.
Theorem plan_sound avoid F : length F=69 ->
 forall plan n L prior, plan_ok avoid n L prior plan=true ->
 forall H g, length H=n -> label6 H g ->
 numbered_for avoid F g (seq 0 n) L -> respects F g n prior -> False.
Proof.
 intro D. induction plan as [blocks paths fees bonus scale|t yes Y no N];
 intros n L prior P H g E G K V;cbn [plan_ok] in P;subst n.
 - apply andb_true_iff in P as (A&B).
   destruct (force_on (seq 0 (length H)) _ _ _ _ _ _ _ _ _ K D B) as (r&R&T).
   exact (justify_hit _ _ _ _ _ V A _ R T).
 - rewrite !andb_true_iff in P. destruct P as ((A&B)&C).
   apply nodupb_NoDup in A.
   apply (N _ _ _ C _ _ eq_refl G K). intros m p [J|J];[|apply V,J].
   injection J;intros;subst m p. split;[lia|].
   intros r R T. destruct (add_numbers6 _ _ _ _ _ _ K G R T A) as (X&f&M&O&Z).
   apply (Y _ _ _ B (H++X) f);[rewrite app_length,M;auto|auto|rewrite M in Z;exact Z|].
   pose proof (respects_more _ _ _ _ _ _ G O V) as W.
   rewrite app_length,M in W;exact W.
Qed.
Definition initial_bans (n:nat) (gone:Family) := map (fun t=>(n,t)) gone.
Lemma initial_respects F g n gone : omits F g n gone ->
 respects F g n (initial_bans n gone).
Proof.
 intros O m p I. apply in_map_iff in I as (q&E&Q);injection E;intros;subst.
 split;[lia|intros r R;apply O;auto].
Qed.
