From Coq Require Export NArith.
Require Export Caps.
Import ListNotations.
Definition Inj (f:N->N) := f 0%N=0%N /\ (forall x y,f x=f y->x=y).
Definition recolor f z := lab (f (za z)) (f (zb z)) (f (zc z)) (f (zd z)).
Lemma next_name f (n x:N) : Inj f ->
 exists g, Inj g /\ In (g x) (names n) /\ forall y, (f y<=n)%N -> g y=f y.
Proof.
 intros [Z I].
 assert (inN:forall t, (t<=N.succ n)%N -> In t (names n)).
 { intros t H. unfold names. apply in_map_iff. exists (N.to_nat t). split;[apply N2Nat.id|].
   apply in_seq;lia. }
 destruct (N.le_gt_cases (f x) (N.succ n)) as [A|A].
 - exists f. split;[split;auto|]. split;auto.
 - set (g:=fun y=>if N.eq_dec (f y) (f x) then N.succ n else
                if N.eq_dec (f y) (N.succ n) then f x else f y).
   exists g. split.
   + split;[unfold g;rewrite Z;repeat destruct N.eq_dec;lia|].
     intros u v. unfold g;repeat destruct N.eq_dec;intro E;apply I;lia.
   + split.
     * apply inN. unfold g;destruct N.eq_dec;lia.
     * intros y H. unfold g;repeat destruct N.eq_dec;lia.
Qed.
Lemma canon z : exists f, Inj f /\ In (recolor f z) labels.
Proof.
 destruct z as [a b c d].
 destruct (next_name (fun x=>x) 0 a ltac:(split;auto)) as (f1&I1&A&_).
 destruct (next_name f1 (f1 a) b I1) as (f2&I2&B&D2).
 destruct (next_name f2 (N.max (f2 a) (f2 b)) c I2) as (f3&I3&C&D3).
 destruct (next_name f3 (N.max (f3 a) (N.max (f3 b) (f3 c))) d I3) as (f4&I4&D&D4).
 exists f4. split;auto. unfold labels,recolor. cbn [za zb zc zd].
 apply in_flat_map. exists (f4 a). split.
 - rewrite (D4 a),(D3 a),(D2 a) by lia;assumption.
 - apply in_flat_map. exists (f4 b). split.
   + rewrite (D4 b),(D4 a),(D3 b),(D3 a),(D2 a) by lia;assumption.
   + apply in_flat_map. exists (f4 c). split.
     * rewrite (D4 c),(D4 a),(D4 b),(D3 a),(D3 b) by lia;assumption.
     * apply in_map_iff. exists (f4 d). split;[reflexivity|].
       rewrite (D4 a),(D4 b),(D4 c) by lia;assumption.
Qed.
Section Relabel.
Variable f:N->N.
Hypothesis I:Inj f.
Lemma paint_eq x y : N.eqb (f x) (f y)=N.eqb x y.
Proof. apply boolProp;rewrite !N.eqb_eq;split;[apply I|congruence]. Qed.
Lemma paint_ne x : ne0 (f x)=ne0 x.
Proof. unfold ne0. pose proof (paint_eq x 0) as E. rewrite (proj1 I) in E. rewrite E;auto. Qed.
Lemma paint_cap A B a b c d : Profiles.cap A B (f a) (f b) (f c) (f d)=Profiles.cap A B a b c d.
Proof.
 assert (K:forall (t:bool) x,(if t then f x else 0%N)=f (if t then x else 0%N)) by (intros [] x;[reflexivity|symmetry;exact (proj1 I)]).
 unfold Profiles.cap. rewrite !K. unfold limit. rewrite !paint_ne,!paint_eq;reflexivity.
Qed.
Lemma paint_lookup T a b c : Profiles.lookup T (f a) (f b) (f c)=Profiles.lookup T a b c.
Proof. unfold Profiles.lookup,pattern. rewrite !paint_ne,!paint_eq;reflexivity. Qed.
Lemma paint_accept T z m p : allowed_counts T (recolor f z) m p=allowed_counts T z m p.
Proof. unfold allowed_counts,recolor. cbn [za zb zc zd]. rewrite !paint_cap,!paint_lookup;reflexivity. Qed.
Lemma paint_special z m p : special (recolor f z) m p=special z m p.
Proof. unfold special,recolor. cbn [za zb zc zd]. rewrite !paint_ne,!paint_eq;reflexivity. Qed.
Lemma paint_tr z : tr (recolor f z)=tr z.
Proof. unfold tr,occupied,recolor. cbn [za zb zc zd]. rewrite !paint_ne;reflexivity. Qed.
End Relabel.
