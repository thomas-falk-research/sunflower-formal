Require Export Energy.
Import ListNotations.
Local Open Scope nat_scope.
Lemma other_side n L A B : Regular (S n) L -> In A L -> In B (miss A L) ->
 num B L <= length (touch A L).
Proof.
 intros U I J. apply NoDup_incl_length;[apply NoDup_filter,SetNoDup_NoDup,U|].
 intros C X. pose proof X as Y. apply in_DisjointFrom in Y as [M E].
 apply in_Meeting. split;[exact M|]. intro Z.
 apply (apart_inter n L A U I B C J);[apply in_DisjointFrom;split;auto|exact E].
Qed.
Local Open Scope Z_scope.
Lemma strip_inter x A B :
 SetEq (inter (strip x A) (strip x B)) (strip x (inter A B)).
Proof.
 split;intros z J.
 - apply in_inter_iff in J. destruct J as [U V]. apply in_strip in U,V.
   apply in_strip. rewrite in_inter_iff;tauto.
 - apply in_strip in J. rewrite in_inter_iff in J. apply in_inter_iff.
   split;apply in_strip;tauto.
Qed.
Lemma sync x A B : NoDup A -> In x A -> In x B ->
 S (length (inter (strip x A) (strip x B)))=length (inter A B).
Proof.
 intros NA X Y. assert (J:In x (inter A B)) by (apply in_inter_iff;auto).
 pose proof (@inter_NoDup A B NA) as N.
 rewrite (length_seteq_NoDup _ _ (@inter_NoDup _ _ (proj1 (strip_info _ _ NA X)))
  (proj1 (strip_info _ _ N J)) (strip_inter x A B)).
 rewrite (proj2 (strip_info _ _ N J)). destruct (inter A B);[contradiction|cbn;lia].
Qed.
Lemma tally_image {X Y} (f:Y->Z) (g:X->Y) L : tally f (map g L)=tally (fun x=>f (g x)) L.
Proof. induction L;cbn [tally map];congruence. Qed.
Lemma tally_const {X} (L:list X) (f:X->Z) q : (forall x,In x L -> f x=q) -> tally f L=q*mass L.
Proof.
 unfold mass. induction L as [|a L IH];intros T;cbn [tally length];[lia|].
 specialize (IH (fun x I=>T x (or_intror I))). rewrite (T a (or_introl eq_refl)),Nat2Z.inj_succ;lia.
Qed.
(** Intersections of size j appear in precisely j one-point links,
    each time with size j-1. *)
Definition kernel (f:nat->Z) A B := f (length (inter A B)).
Definition pairsum f F := tally (fun A=>tally (kernel f A) F) F.
Definition lift (f:nat->Z) (j:nat) := Z.of_nat j*f (j-1)%nat.
Definition entry f x A B := if memb x A && memb x B then
  kernel f (strip x A) (strip x B) else 0.
Lemma one_pair n F f A B : Regular n F -> In A F ->
  tally (fun x=>entry f x A B) (points F) = kernel (lift f) A B.
Proof.
 intros U I. pose proof (proj2 (member_size _ _ U _ I)) as N.
 transitivity (tally (fun x=>if memb x A then
       if memb x B then f (length (inter A B)-1)%nat else 0 else 0) (points F)).
 - apply sum_same. intros x J. unfold entry,kernel.
   destruct (memb x A) eqn:H;[|reflexivity]. destruct (memb x B) eqn:G;[|reflexivity].
   apply memb_true_iff in H,G. pose proof (sync _ _ _ N H G).
   cbn [andb]. f_equal. lia.
 - rewrite (incidence_tally n) by assumption. rewrite sum_mark.
   assert (K:filter (fun x=>memb x B) A=inter A B).
   { unfold inter. apply filter_ext. intro x.
     destruct (in_dec_nat x B);[apply memb_true_iff|apply memb_false_iff];auto. }
   rewrite K. unfold kernel,mass,lift. ring.
Qed.
Lemma on_link x F f :
 tally (fun A=>tally (entry f x A) F) F = pairsum f (Lx x F).
Proof.
 unfold pairsum. rewrite Lx_eq,tally_image.
 assert (E:forall A, memb x A=true -> tally (entry f x A) F =
     tally (kernel f (strip x A)) (map (strip x) (starF x F))).
 { intros A Q. unfold entry,starF. rewrite Q. cbn [andb].
   induction F as [|B F IH];[reflexivity|]. cbn [tally filter].
   destruct (memb x B);cbn [map tally];lia. }
 assert (W:forall G, tally (fun A=>tally (entry f x A) F) G =
   tally (fun A=>tally (kernel f (strip x A)) (map (strip x) (starF x F))) (starF x G)).
 { unfold starF at 2. induction G as [|A G IH];[reflexivity|]. cbn [tally filter]. rewrite IH.
   destruct (memb x A) eqn:T;cbn [tally];[rewrite E by auto;lia|].
   assert (Z0:tally (entry f x A) F=0).
   { unfold entry. rewrite T. clear E IH. induction F;cbn [andb tally];auto. }
   lia. }
 apply W.
Qed.
Theorem lift_exact n F f : Regular n F ->
 pairsum (lift f) F = tally (fun x=>pairsum f (Lx x F)) (points F).
Proof.
 intro U. unfold pairsum at 1.
 transitivity (tally (fun A=>tally (fun B=>tally (fun x=>entry f x A B) (points F)) F) F).
 - apply sum_same. intros A I. apply sum_same. intros B J. symmetry. apply (one_pair n);auto.
 - transitivity (tally (fun A=>tally (fun x=>tally (entry f x A) F) (points F)) F).
   + apply sum_same. intros A I. rewrite tally_exchange. reflexivity.
   + rewrite tally_exchange. apply sum_same. intros x J. apply on_link.
Qed.
Definition sign j := match j with O=>1 | _=> -1 end.
Lemma by_sign A F :
 tally (kernel sign A) F = 2*mass (miss A F)-mass F.
Proof.
 unfold kernel,miss,DisjointFrom,mass. induction F as [|B L IH];[reflexivity|].
 cbn [tally filter length]. destruct (disjointb A B) eqn:E.
 - apply disjointb_correct in E. rewrite (@Disjoint_inter_empty _ _ E).
   cbn [length sign]. lia.
 - apply disjointb_false_iff in E as (x&I&J).
   assert (U:In x (inter A B)) by (apply in_inter_iff;auto).
   destruct (inter A B);[contradiction|cbn [length sign];lia].
Qed.
Lemma sign_sum F : pairsum sign F = 2*ordered F - mass F * mass F.
Proof.
 unfold pairsum,ordered. generalize F at 2 4 6. intro L.
 induction L as [|A L IH];[unfold mass;cbn;lia|].
 cbn [tally]. rewrite by_sign,IH. unfold mass. cbn [length]. rewrite Nat2Z.inj_succ. ring.
Qed.
Theorem mantel n L : Regular (S n) L ->
  2*ordered L <= mass L*mass L - (mass L-2*Z.of_nat (peak L))^2.
Proof.
 intro U. destruct L as [|A G] eqn:K;[reflexivity|]. rewrite <-K in *.
 destruct (choose_win L ltac:(rewrite K;discriminate)) as [Y W].
 rewrite (peak_eq _ _ W).
 pose proof (part_perm (disjointb Y) L) as E.
 change (Permutation L (miss Y L ++ touch Y L)) in E.
 unfold ordered. rewrite (tsum_perm _ _ _ E),tsum_app.
 assert (H:tally (fun S=>mass (miss S L)) (miss Y L)<= mass (miss Y L)*mass (touch Y L)).
 { apply sum_below. intros B I. pose proof (other_side n L Y B U (proj1 W) I).
   unfold num,mass in *. lia. }
 assert (G1:tally (fun S=>mass (miss S L)) (touch Y L)<=mass (touch Y L)*mass (miss Y L)).
 { apply sum_below. intros B I. apply in_Meeting in I as [I _].
   specialize (proj2 W _ I) as X. unfold num,mass in *. lia. }
 pose proof (dec_sum Y L) as D. unfold num,mass in *. rewrite <- D. rewrite Nat2Z.inj_add. nia.
Qed.
Print Assumptions lift_exact. Print Assumptions mantel.
