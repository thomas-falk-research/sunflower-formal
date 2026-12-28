Require Export Dual.
Import ListNotations. Local Open Scope Z_scope.
Definition toll c := 3*c*(3-c).
Lemma toll_ub c : toll c<=6.
Proof. unfold toll. destruct (Z_le_gt_dec c 1);nia. Qed.
Definition block n := match n with
 | 5%nat=>225 | 6%nat=>288 | 7%nat=>377 | 8%nat=>490 | 9%nat=>621 | 10%nat=>770
 | _=>1000 end.
Definition fits_block K :=
 let L:=fam K in let b:=pairsum token L in
 (b<=?block (length K)) &&
 forallb (fun x=>b + toll (deg L x) <=? block (length K)) (points L).
Lemma block_table : forallb fits_block catalogue=true.
Proof. exact (eq_refl true <: forallb fits_block catalogue=true). Qed.
Lemma token_perm L M : Permutation L M -> pairsum token L=pairsum token M.
Proof.
 intro P. unfold pairsum. rewrite (tsum_perm _ _ _ P). apply sum_same.
 intros A I. rewrite (tsum_perm _ _ _ P);auto.
Qed.
Lemma normal_tokens H : Regular 3 H -> pairsum token (fam (map rowmask H))=pairsum token H.
Proof.
 intro U. unfold fam. rewrite map_map. unfold pairsum.
 rewrite tally_image. apply sum_same. intros A J. rewrite tally_image. apply sum_same.
 intros B W. unfold kernel.
 rewrite (length_seteq_NoDup _ _ (@inter_NoDup _ _ (bits_NoDup _))
   (@inter_NoDup _ _ (proj2 (member_size _ _ U _ J)))
   (inter_SetEq_compat _ _ _ _ (bits_seteq A) (bits_seteq B)));auto.
Qed.
Lemma normal_deg H x : deg (fam (map rowmask H)) x=deg H x.
Proof.
 unfold deg,mass,starF,fam. rewrite map_map.
 induction H as [|A H IH];[auto|]. cbn [map filter].
 rewrite (memb_SetEq _ _ x (bits_seteq A)). destruct (memb x A);cbn [length];lia.
Qed.
Lemma relabel_tokens g h (I:forall z:nat,h (g z)=z) H :
 Regular 3 H -> pairsum token (rmapF g H)=pairsum token H.
Proof.
 intros U. unfold pairsum,rmapF. rewrite tally_image. apply sum_same.
 intros A J. rewrite tally_image. apply sum_same. intros B W. unfold kernel.
 pose proof (proj2 (member_size _ _ U _ J)) as N.
 rewrite (length_seteq_NoDup _ _ (@inter_NoDup _ _ (rmap_NoDup g h I A N))
    (rmap_NoDup g h I _ (@inter_NoDup _ _ N)) (rmap_inter g h I A B)).
 unfold rmap;rewrite map_length;auto.
Qed.
Lemma rel_memb22 g h (I:forall z:nat,h (g z)=z) x A : memb (g x) (rmap g A)=memb x A.
Proof.
 apply boolProp. rewrite !memb_true_iff. split;[|apply in_map].
 intro J. apply in_map_iff in J as (v&E&V). apply (f_equal h) in E. rewrite !I in E. congruence.
Qed.
Lemma rel_star22 g h (I:forall z:nat,h (g z)=z) x K :
 starF (g x) (rmapF g K)=rmapF g (starF x K).
Proof.
 unfold starF,rmapF. induction K as [|A K IH];[reflexivity|].
 cbn [map filter]. rewrite (rel_memb22 _ _ I). destruct (memb x A);cbn [map];congruence.
Qed.
Lemma block_cost H x : PB 3 H ->
 pairsum token H + toll (deg H x) <= block (length H).
Proof.
 intro W. destruct (census_complete H W) as (K&C&(g&h&I&J&A&B)&D).
 destruct W as (U&N&_&M). assert (V:Regular 3 H) by (split;auto).
 destruct (inverse_cover _ _ g h I J A B) as [R S].
 assert (P:Permutation (map rowmask (rmapF h H)) K).
 { apply NoDup_Permutation.
   - apply NoDup_mask_of_Distinct,(rmapF_Distinct h g J),N.
   - rewrite <- (map_mask_fam K). apply NoDup_mask_of_Distinct,(template K C).
   - intro i. rewrite <- (map_mask_fam K),!in_map_iff. split;intros (Z&<-&L).
     + destruct (R Z L) as (Y&G&E). exists Y. split;[symmetry;apply SetEq_mask|];auto.
     + destruct (S Z L) as (Y&G&E). exists Y. split;[symmetry;apply SetEq_mask|];auto. }
 pose proof (Permutation_map bits P) as Q.
 change (Permutation (fam (map rowmask (rmapF h H))) (fam K)) in Q.
 assert (V1:Regular 3 (rmapF h H)).
 { destruct (relabel_preserves h g J 3 3 H U N M) as (U1&N1&_&M1). split;auto. }
 assert (Z:deg H x = deg (fam K) (h x)).
 { transitivity (deg (rmapF h H) (h x)).
   - unfold deg,mass. rewrite (rel_star22 _ _ J),rmapF_length;auto.
   - rewrite <-normal_deg. unfold deg,mass,starF. 
     pose proof (tsum_perm (fun A=> if memb (h x) A then 1 else 0) _ _ Q) as EQ.
     rewrite !sum_mark in EQ. unfold mass in EQ;lia. }
 rewrite <-D,Z,<- (relabel_tokens _ _ J H V),<- (normal_tokens _ V1),(token_perm _ _ Q).
 pose proof block_table as E. rewrite forallb_forall in E. specialize (E K C).
 unfold fits_block in E. cbv zeta in E. apply andb_true_iff in E as [E G].
 apply Z.leb_le in E. rewrite forallb_forall in G.
 destruct (in_dec_nat (h x) (points (fam K))) as [F|F];[apply Z.leb_le,G,F|].
 assert (Y:starF (h x) (fam K)=[]).
 { destruct (starF (h x) (fam K)) as [|T L] eqn:O;[reflexivity|].
   exfalso. assert (X:In T (starF (h x) (fam K))) by (rewrite O;left;auto).
   apply filter_In in X as [X Y]. apply F,in_points. exists T;split;auto. apply memb_true_iff,Y. }
 unfold deg,mass. rewrite Y. cbn [length Z.of_nat toll]. unfold toll. lia.
Qed.
Print Assumptions block_cost.
