Require Export Trace.
Import ListNotations.
Definition plan := (nat * list nat)%type.
Definition pick (H:Family) i := nth i H [].
Fixpoint owners H (T:list row) (p:list nat) : bool :=
 match T,p with
 | [],[]=>true
 | t::ts,i::js=>(length t =? 2) && (i <? length H) &&
      subsetf t (pick H i) && owners H ts js
 | _,_=>false
 end.
Definition submitted (H:Family) b (c:plan) :=
 let A:=pick H (fst c) in
 (fst c <? length H) && (length (paid H A) <=? b) && owners H (paid H A) (snd c).
Lemma owners_sound H T p : owners H T p=true -> forallb (backed H) T=true.
Proof.
 revert p. induction T as [|t T IH];intros [|i p] K;try discriminate;try reflexivity.
 cbn [owners] in K. rewrite !andb_true_iff in K. destruct K as [[[L J] Q] P].
 cbn [forallb]. unfold backed at 1. rewrite L,(IH _ P). rewrite andb_true_r.
 apply existsb_exists. exists (pick H i). split;[apply nth_In,Nat.ltb_lt,J|exact Q].
Qed.
Lemma plan_key H b c : submitted H b c=true -> Key H (pick H (fst c)) b.
Proof.
 unfold submitted. cbv zeta. rewrite !andb_true_iff. intros [[A B] C].
 split;[apply nth_In,Nat.ltb_lt,A|]. unfold price. rewrite B. exact (owners_sound _ _ _ C).
Qed.
Definition loss H A := let T:=paid H A in
  4 * length (filter (fun t=>negb (backed H t)) T) + length T.
Definition as_nat T := map (fun a=>BinNat.N.to_nat (rowmask a)) T.
Definition proof_state k :=
 let H:=fam k in (as_nat (openTr H),map (fun a=>(as_nat (paid H a), loss H a)) H).
