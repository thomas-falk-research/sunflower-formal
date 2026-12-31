(** A denial concerns a set of planted rows, in any ambient numbering.
    It may be reused after any checked change of labels. *)
Require Export TraceDomain.
Import ListNotations. Local Open Scope nat_scope.

Definition denied avoid L := forall F g W,
 length F=69 -> numbered_for avoid F g W L -> False.
Definition denials avoid db := forall L,In L db -> denied avoid L.

Lemma restrict_rows avoid F g W L T : numbered_for avoid F g W L -> incl T L ->
 numbered_for avoid F g W T.
Proof. intros (U&N&D&G&K) I. repeat (split;[assumption|]). intros t J;apply K,I,J. Qed.

Definition fits n L := forallb (fun t => containsb t (seq 0 n)) L.
Lemma set_range avoid F g W L n : numbered_for avoid F g W L ->
 fits n L=true -> numbered_for avoid F g (seq 0 n) L.
Proof.
 intros (U&N&D&G&K) P. unfold fits in P;rewrite forallb_forall in P.
 split;auto;split;auto;split;[apply seq_NoDup|split;auto].
 intros t I;destruct (K t I) as (A&B&C);split;auto;split;auto.
 apply containsb_true_iff,P,I.
Qed.

Definition moves L T p := is_permb p && forallb (fun r =>
 cg_nodupb r && existsb (seteqf (rmap (pf p) r)) L) T.
Lemma move_denied avoid L T p : moves L T p=true -> denied avoid T -> denied avoid L.
Proof.
 unfold moves;rewrite andb_true_iff,forallb_forall.
 intros (P&R) H F g W D (U&N&E&(h&G)&K).
 apply (H F (fun i=>g (pf p i)) (points T) D).
 split;auto;split;auto;split;[apply points_NoDup|]. split.
 - exists (fun i=>pinv p (h i));intros;rewrite G;apply pinv_pf,P.
 - intros t I. specialize (R t I);apply andb_true_iff in R as (M&Y).
   split;[apply nodupb_NoDup,M|split].
   + intros x X;apply in_points;exists t;auto.
   + apply existsb_exists in Y as (u&J&Z). apply seteqf_correct in Z.
     destruct (K _ J) as (_&_&r&A&B). exists r;split;auto.
     unfold rmap;rewrite <- map_map. eapply SetEq_trans;[apply SetEq_map,Z|exact B].
Qed.

Definition lookup_move (db:list Family) L (p:row) (i:N) :=
 match nth_error db (N.to_nat i) with Some T=> moves L T p | None=>false end.
Lemma lookup_denied avoid db L p i : denials avoid db ->
 lookup_move db L p i=true -> denied avoid L.
Proof.
 intros D. unfold lookup_move. destruct (nth_error _ _) as [t|] eqn:E;[|discriminate].
 intro P;apply (move_denied _ _ _ _ P),D. eapply nth_error_In;exact E.
Qed.

Lemma as_label g n : (exists h,forall i,h (g i)=i) ->
 exists H,length H=n /\ label6 H g.
Proof.
 intro G. exists (rmap g (seq 0 n)). unfold rmap. rewrite map_length,seq_length.
 split;auto. split;auto;intros i I;rewrite map_length,seq_length in I.
 rewrite (nth_indep _ 0 (g 0)) by (rewrite map_length,seq_length;auto).
 rewrite map_nth,seq_nth;auto.
Qed.

Record chart := Chart {
 excluded : Family;
 prefix : nat;
 planted : Family;
 removed : list offer_cut
}.
Definition traces c := domain (excluded c) (prefix c) (planted c) (map pivot_trace (removed c)).
Definition ready c := fits (prefix c) (planted c)=true /\
 priced (excluded c) (prefix c) (planted c) (removed c).
Lemma traces_in c F g W L r : ready c -> length F=69 ->
 numbered_for (excluded c) F g W (planted c ++ L) ->
 In r F -> In (pull g r (seq 0 (prefix c))) (traces c).
Proof.
 intros (B&A) M K I.
 pose proof (set_range _ _ _ _ _ _ (restrict_rows _ _ _ _ _ _ K (incl_appl _ (incl_refl _))) B) as T.
 destruct (as_label g (prefix c) (proj1 (proj2 (proj2 (proj2 K))))) as (H&D&G).
 apply (domain_sound _ _ _ _ _ _ T);auto. exact (proj1 (trace_cut _ _ _ _ _ _ _ D G T M A)).
Qed.

Definition widen n m D :=
 flat_map (fun q:row=>map (app q) (subs_le (4-length q) (seq n m))) D.
Lemma widen_in c F g L r m : ready c -> length F=69 ->
 numbered_for (excluded c) F g (seq 0 (prefix c+m)) (planted c ++ L) -> In r F ->
 In (pull g r (seq 0 (prefix c+m))) (widen (prefix c) m (traces c)).
Proof.
 intros A M K I. pose proof (projected_row _ _ _ _ _ _ K I) as J.
 apply subs_le_length in J. pose proof (traces_in _ _ _ _ _ _ A M K I) as T.
 rewrite seq_app in J |- *. unfold pull in *;rewrite filter_app in J |- *.
 rewrite app_length in J. apply in_flat_map. eexists;split;[exact T|].
 apply in_map,filter_in_subs_le. cbn [Nat.add] in *;lia.
Qed.
