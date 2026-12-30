Require Export Islands.
Import ListNotations. Local Open Scope nat_scope.

Definition all_paid K:=Trace.price (fam K) (points (fam K)) 3.
Definition left7:=filter (fun K=>(length K=?7)&&negb (all_paid K)) catalogue.
Lemma three_left : left7=[nth 59 catalogue [];nth 60 catalogue [];nth 65 catalogue []].
Proof. vm_compute;reflexivity. Qed.
Lemma paid_rows L Y H : Regular 3 L -> SubFamilySetEq (miss Y L) H ->
 SubFamilySetEq H (miss Y L) -> Trace.price H (points H) 3=true ->
 length (touch (points (miss Y L)) (touch Y L))<=3.
Proof.
 intros Reg C E P. pose proof (points_SetEq _ _ C E) as X.
 apply andb_true_iff in P as [U V]. apply Nat.leb_le in U.
 rewrite forallb_forall in V. eapply Nat.le_trans;[|exact U].
 apply (charge (project H)).
 - intros S J. apply in_Meeting in J as [J J1]. apply filter_In. split.
   + exact (shadow _ _ _ Reg C E _ J).
   + apply negb_true_iff,Bool.not_true_iff_false. rewrite disjf_correct.
     intros D;apply J1. intros x M N. apply (D x);[apply in_tr;split|];auto;apply (proj1 X),M.
 - intros t T. pose proof (V _ T) as Bk.
   apply filter_In in T as [T _]. apply filter_In in T as [T _].
   pose proof (cap_once _ _ _ t Reg E (subs_le_elem_NoDup 2 _ _ (points_NoDup H) T) Bk) as Cap.
   unfold touch,Meeting in *. rewrite filter_filter_comm.
   eapply Nat.le_trans; [|exact Cap]. apply length_filter_impl.
   intros S _ J. apply andb_true_iff in J as [J _]. apply seteqf_correct in J. apply containsb_true_iff.
   intros x K. apply (proj1 J) in K. apply in_tr in K;tauto.
Qed.
Lemma paid_transport L Y K g h :
 Regular 3 L -> (forall x:nat,g (h x)=x) ->
 SubFamilySetEq (miss (rmap h Y) (rmapF h L)) (fam K) ->
 SubFamilySetEq (fam K) (miss (rmap h Y) (rmapF h L)) -> all_paid K=true ->
 length (touch (points (miss Y L)) (touch Y L))<=3.
Proof.
 intros (U&R&F) Z D E P. destruct (relabel_preserves h g Z 3 3 L U R F) as (U'&R'&_&F').
 pose proof (paid_rows _ _ _ (conj U' (conj R' F')) D E P) as B.
 rewrite (proj1 (rel_parts h g Z Y L)),(proj2 (rel_parts h g Z Y L)) in B.
 rewrite <- (rmapF_length h). eapply Nat.le_trans;[|exact B].
 apply NoDup_incl_length.
 - rewrite <-(proj2 (rel_parts h g Z _ _)),<-(proj2 (rel_parts h g Z _ _)).
   apply NoDup_filter,NoDup_filter,SetNoDup_NoDup,R'.
 - intros A I. apply in_map_iff in I as (S&<-&J). apply in_Meeting in J as [J N].
   apply in_Meeting;split;[apply in_map,J|]. intro M;apply N. intros x X V.
   apply in_points in X as (T&T1&T2).
   apply (M (h x));[apply in_points;exists (rmap h T);split|];apply in_map;auto.
Qed.
Theorem peak_seven F x Y : Regular 4 F -> Intersecting F -> maximal F x ->
 13<=length (starF x F)<=16 -> 35<=length F -> In Y (Lx x F) -> num Y (Lx x F)=7 ->
 exists K g h,In K left7 /\ Tolls.names (miss Y (Lx x F)) K g h.
Proof.
 intros U J M D V I K7. set (L:=Lx x F) in *.
 assert (W:length L=length (starF x F)) by (unfold L;rewrite Lx_eq,map_length;auto).
 pose proof (Lx_reg x F U) as P;fold L in P.
 destruct (census_complete _ (apart_PB 2 L Y P I)) as (K&C&(g&h&X&Z&A&B)&N).
 destruct (all_paid K) eqn:H.
 2:{ exists K,g,h;split;[apply filter_In;split;auto;rewrite H,N;unfold num in K7;rewrite K7;auto|unfold Tolls.names;auto]. }
 destruct (inverse_cover _ _ _ _ X Z A B) as [S T].
 rewrite <-(proj1 (rel_parts h g Z Y L)) in S,T.
 pose proof (paid_transport _ _ _ _ _ P Z S T H) as O.
 set (G:=miss Y L) in *. set (Q:=miss (points G) (touch Y L)).
 assert (IG:incl G L) by (intros a E;apply in_DisjointFrom in E;tauto).
 assert (IQ:incl Q L) by (intros a E;apply in_DisjointFrom in E as [E _];apply in_Meeting in E;tauto).
 assert (Sep:Disjoint (points G) (points Q)).
 { intros y E R;apply in_points in R as (R&R1&R2);apply in_DisjointFrom in R1 as [_ R1];apply (R1 y);auto. }
 assert (PBQ:PB 3 Q).
 { apply (pb_part L Q P IQ);[apply NoDup_filter,NoDup_filter,SetNoDup_NoDup,P|].
   assert (E:exists R,In R G) by (change (length G=7) in K7;destruct G as [|a l];[discriminate|eauto using in_eq]).
   destruct E as (R&R1). assert (A1:incl Q (miss R L)).
   { intros a E;apply in_DisjointFrom;split;auto. intros z Z1 Z2;apply (Sep z);apply in_points;eauto. }
   intros a b E1 E2;apply (apart_inter 2 _ _ P (IG _ R1));auto. }
 exfalso. assert (Z1:length F<35).
 { apply (partial_blocks F x G Q U J M D (apart_PB 2 _ _ P I) PBQ Sep IG IQ).
   pose proof (dec_sum Y L) as First. change (length G + length (touch Y L) = length L) in First. pose proof (dec_sum (points G) (touch Y L)) as R1.
   change (length Q + length (touch (points G) (touch Y L)) = length (touch Y L)) in R1.
   change (length G=7) in K7. unfold window;rewrite K7.
   apply andb_true_iff;split;auto. apply orb_true_iff;right;apply andb_true_iff;split;auto;apply Nat.leb_le;lia. }
 lia.
Qed.
