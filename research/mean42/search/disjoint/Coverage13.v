(** Match each surviving least key to a verified guard. *)
Require Export Identify.
From Sunflower Require Import IotaRate.
Import ListNotations.
Local Open Scope nat_scope.

Definition same13 (K L:list N) :=
 if list_eq_dec N.eq_dec K L then true else false.
Definition identified K (m:nat*list nat) :=
 let p:=snd m in
 match nth_error guarded13 (fst m) with
 | None=>false
 | Some (L,_)=>is_permb p && same13 (rkey (fam L) p) K
 end.
Fixpoint ids_ok T W :=
 match T,W with
 | [],[]=>true
 | K::R,m::M=>identified K m && ids_ok R M
 | _,_=>false
 end.
Lemma all_ids : ids_ok leaves13 matches13=true.
Proof. exact (eq_refl true <: ids_ok leaves13 matches13=true). Qed.
Local Opaque guarded13 matches13 leaves13.
Lemma covered_key L p : is_permb p=true ->
 Covered (fam (rkey (fam L) p)) (fam L).
Proof.
 intro P. exists (pf p),(pinv p). split;[apply pinv_pf,P|].
 split;[apply pf_pinv,P|]. unfold rkey. rewrite rmapF_eq. split.
 - intros X H. apply in_map_iff in H as (u&<-&I).
   apply in_key in I as (s&V&->). exists s;split;auto;apply bits_seteq.
 - intros s I. exists (bits (rowmask s));split.
   + apply in_map,in_key;exists s;auto.
   + apply SetEq_sym,bits_seteq.
Qed.
Lemma ids_sound T W : ids_ok T W=true ->
 forall K,In K T -> listed13 (fam K).
Proof.
 revert W;induction T as [|a t IH];intros [|[i p] M] H K I;try discriminate;try contradiction.
 cbn [ids_ok] in H. apply andb_true_iff in H as [A B]. destruct I as [<-|J];[|exact (IH _ B _ J)].
 unfold identified in A;cbn [fst snd] in A.
 destruct (nth_error guarded13 i) as [[L y]|] eqn:E;[|discriminate].
 apply andb_true_iff in A as [P Q]. unfold same13 in Q.
 destruct (list_eq_dec N.eq_dec (rkey (fam L) p) a) as [<-|];[|discriminate].
 destruct (covered_key L p P) as (g&h&D).
 exists L,y,g,h;split;[apply nth_error_In in E;auto|exact D].
Qed.

Theorem coverage13 G : Regular 3 G -> length G=13 ->
 (forall A,In A G -> num A G<=6) -> listed13 G.
Proof.
 intros U N P. destruct (reach46 G (conj U P) N) as (K&J&E).
 destruct (ids_sound _ _ all_ids _ J) as (L&y&g&h&I&H).
 assert (C:Covered (fam K) (fam L)) by (exists g,h;exact H).
 destruct (Covered_trans _ _ _ E C) as (u&v&D). exists L,y,u,v;auto.
Qed.
Theorem no_intersecting35 F : Regular 4 F -> Intersecting F -> length F=35 -> False.
Proof.
 intros U J N. destruct (intersecting35 _ U J N) as (x&P).
 destruct (must_escape _ _ U J N P) as (G&_&V&L&H&K).
 apply K,coverage13;auto.
Qed.
Theorem iota34 : IotaAtMost 4 34.
Proof.
 intros F U D J V. destruct (le_dec (length F) 34);auto.
 destruct (take_rows F 35 (conj U (conj D V)) ltac:(lia)) as (Y&N&I).
 exfalso;eapply no_intersecting35;[exact Y| |exact N]. intros A B H K;apply J;auto.
Qed.
Theorem eight69 F : Regular 4 F -> length F=69 ->
 eight_types F /\ forall R,In R F -> 19<=num R F.
Proof.
 intros U N. destruct (remaining69 F U N) as [(G&V&L&H&K)|J];auto.
 exfalso;apply K,coverage13;auto.
Qed.
Theorem via_eight :
 (forall F,Regular 4 F -> length F=69 -> eight_types F ->
  (forall R,In R F -> 19<=num R F) -> False) -> GAtMost 4 68.
Proof. apply via_coverage_and_eight,coverage13. Qed.
