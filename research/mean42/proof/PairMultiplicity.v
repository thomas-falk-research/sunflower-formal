(** Universal integrality check on the codegrees of exceptional pairs.
    Count each pair once by its ordinary order on natural labels. *)
Require Export ColourBound OverlapTests.
Import ListNotations. Local Open Scope Z_scope.
Definition co_count F (p:nat*nat) :=
 length (starF (snd p) (starF (fst p) F)).
Definition pair_class F q :=
 let E:=exceptions F in
 filter (fun p=>Nat.ltb (fst p) (snd p) && Nat.eqb (co_count F p) q) (list_prod E E).
Definition occurrences R (p:nat*nat) :=
 if memb (fst p) R && memb (snd p) R then 1 else 0.
Definition pair_hits F q R := tally (occurrences R) (pair_class F q).
Lemma occurrences_count F p :
 tally (fun R=>occurrences R p) F=Z.of_nat (co_count F p).
Proof.
 unfold occurrences,co_count,starF. induction F as [|R F IH];[reflexivity|].
 cbn [tally filter]. destruct (memb (fst p) R) eqn:E;cbn [filter andb];
 destruct (memb (snd p) R);cbn [length];lia.
Qed.
Theorem pair_integrality F q :
 tally (pair_hits F q) F=Z.of_nat q*mass (pair_class F q).
Proof.
 unfold pair_hits. rewrite tally_exchange. apply tally_const.
 intros p I. apply filter_In in I as [_ I]. apply andb_true_iff in I as [_ I].
 apply Nat.eqb_eq in I. rewrite occurrences_count,I. reflexivity.
Qed.
Corollary ten_sixes_impossible F : tally (pair_hits F 6) F<>10.
Proof. rewrite pair_integrality. lia. Qed.
Example four_budget :
 4000*69-14282*18=18924 /\ 5738*3<18924 /\ 18924<=5738*4.
Proof. lia. Qed.
Example colour_control : splitb crossed 0=false /\
 col_account crossed 0<=0 /\ col_account f16 0>=1000*16-14282.
Proof.
 split;[vm_compute;reflexivity|]. split.
 - vm_compute;discriminate.
 - apply Z.le_ge. replace 16 with (Energy.deg f16 0) by (vm_compute;reflexivity).
   apply col_account_split;[exact safe16|vm_compute;tauto|vm_compute;reflexivity].
Qed.
Print Assumptions pair_integrality.
Print Assumptions ten_sixes_impossible.
Print Assumptions colour_control.
