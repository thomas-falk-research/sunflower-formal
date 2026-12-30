Require Export PointPrice LocalToll.
Import ListNotations. Local Open Scope nat_scope.
Lemma small_in K : incl (fam (small K)) (fam K).
Proof.
 intros A T;apply in_map_iff in T as (m&<-&T). apply filter_In in T as [T _];apply in_map,T.
Qed.
Lemma base_in K : incl (base K) (points (fam K)).
Proof.
 intros x X;apply in_points in X as (A&I&J). apply in_points;exists A;split;auto;apply small_in,I.
Qed.
Lemma off_five K : ~In 5 (base K).
Proof.
 intro V;apply in_points in V as (A&I&J). apply in_map_iff in I as (m&<-&T).
 apply filter_In in T as [_ T]. apply disjf_correct in T;apply (T _ J);left;auto.
Qed.
Lemma own_names G g h : (forall x:nat,h (g x)=x) -> (forall x,g (h x)=x) ->
 Tolls.names (rmapF g (fam G)) G g h.
Proof. intros;unfold Tolls.names;repeat split;auto;apply SubFamilySetEq_incl,incl_refl. Qed.
Lemma force_five K g h R : (forall x:nat,h (g x)=x) ->
 meets (rmapF g (fam K)) R -> need5 K (cut (small K) h R)=true -> In (g 5) R.
Proof.
 intros X M V. apply existsb_exists in V as (A&I&W);rewrite andb_true_iff,subsetf_correct,disjf_correct in W.
 destruct W as [U D]. specialize (M _ (in_map (rmap g) _ _ I)).
 rewrite <-disjointb_correct,Bool.not_true_iff_false,disjointb_false_iff in M.
 destruct M as (y&Y&T). apply in_rmap_iff in Y as (x&J&->).
 destruct (U _ J) as [<-|L];auto. exfalso;apply (D _ J),in_tr;split;auto.
 apply in_rmap_iff;exists (g x);auto.
Qed.

Lemma small_rate K : In K left7 -> rate (small K)=2.
Proof.
 assert (T:forallb (fun k=>rate (small k)=?2) left7=true) by (vm_compute;reflexivity).
 rewrite forallb_forall in T;intro I;apply Nat.eqb_eq,T,I.
Qed.
Local Opaque left7.
Lemma constrained_pairs H K g h B L u v p :
 Regular 4 H -> In K left7 ->
 (forall x:nat,h (g x)=x) -> (forall x,g (h x)=x) -> Tolls.names B L u v ->
 Disjoint (rmap g (base K)) (points B) ->
 qualified (fam L) p (rate L)=true -> 2<=rate L ->
 (forall R,In R H -> meets (rmapF g (fam K)) R /\ meets B R /\ Disjoint (rmap u p) R) ->
 length H<=residual7 K L p.
Proof.
 intros U I X Z J D P L2 V.
 set (code:=fun R=>(cut (small K) h R,cut L v R)).
 set (rebuild:=fun t:row*row=>rmap g (fst t)++rmap u (snd t)).
 set (a:=saved K). set (b:=extra5 K). set (t:=coversB L p).
 set (t1:=starF (v (g 5)) t).
 set (table:=list_prod a t ++ list_prod b t1).
 assert (T:forall R,In R H -> rate L=2 /\ In (code R) table /\ SetEq (rebuild (code R)) R).
 { intros R R1. destruct (V R R1) as (M&N&Q).
   assert (M0:meets (rmapF g (fam (small K))) R).
   { intros A E;apply M. apply in_map_iff in E as (A1&<-&E). apply in_map,small_in,E. }
   pose proof (own_names (small K) _ _ X Z) as K0.
   destruct (named_cut _ _ _ _ _ K0 M0) as (NA&XA&_&_).
   destruct (named_cut _ _ _ _ _ J N) as (NB&XB&YB&_).
   destruct (cut_limit _ _ _ _ _ [] K0 M0 ltac:(rewrite (small_rate K I);exact (proj2 (proj2 (small_good K I))))
      ltac:(intros x E;contradiction)) as [CA DA]. rewrite (small_rate _ I) in CA,DA. clear I.
   destruct (cut_limit _ _ _ _ _ _ J N P Q) as [CB DB].
   assert (YA:incl (rmap g (cut (small K) h R)) (rmap g (base K))).
   { intros y H1;apply in_rmap_iff in H1 as (w&W&->);apply in_map;apply in_tr in W;tauto. }
   assert (NR:NoDup (rebuild (code R))) by
     (apply cat_nodup;auto;intros y Y1 Y2;apply (D y);auto).
   assert (IR:incl (rebuild (code R)) R) by (apply incl_app;auto).
   pose proof (NoDup_incl_length NR IR) as S. pose proof (proj1 (member_size _ _ U _ R1)) as R4.
   assert (E:length (rebuild (code R))=length (cut (small K) h R)+length (cut L v R)).
   { unfold rebuild,code,rmap;cbn [fst snd];rewrite app_length,!map_length;auto. }
   assert (ER:SetEq (rebuild (code R)) R) by (apply Subset_eq_length_SetEq;auto;lia).
   split;[lia|]. split;auto. specialize (DA ltac:(lia));specialize (DB ltac:(lia)).
   apply in_app_iff. destruct (need5 K (cut (small K) h R)) eqn:G.
   - right;apply in_prod.
     + apply filter_In;auto.
     + apply filter_In;split;auto;apply memb_true_iff.
       pose proof (force_five K _ _ _ X M G) as F. apply (proj2 ER) in F.
       unfold code,rebuild in F;cbn [fst snd] in F. apply in_app_iff in F as [F|F].
       * apply YA in F. rewrite (image _ _ _ _ X) in F;exfalso;exact (off_five K F).
       * apply in_rmap_iff in F as (w&W&Y);rewrite Y,(proj1 J);auto.
   - left;apply in_prod;auto. apply filter_In;rewrite G;auto. }
 unfold residual7. destruct (Nat.eqb_spec (rate L) 2).
 - assert (C:length H<=length table).
   { apply (encode_bound H code);[apply U|intros A A1;apply (T _ A1)|].
     intros A B1 M N E. pose proof (proj2 (proj2 (T A M))) as W. rewrite E in W.
     eapply SetEq_trans;[apply SetEq_sym,W|apply (T _ N)]. }
   unfold table in C;rewrite app_length,!prod_length in C.
   fold a b t. eapply Nat.le_trans;[exact C|apply Nat.add_le_mono_l,Nat.mul_le_mono_l,width1_bound].
 - destruct H;[auto|]. specialize (T _ (in_eq _ _));tauto.
Qed.
