Require Import Transfer48 Concrete.
From Sunflower Require Import Reflect ProductLowerBound.
Import ListNotations. Local Open Scope nat_scope.
(* Stronger versions of the intermediate obligations fail on actual entries. *)
Definition at60 := fam (nth 60 catalogue []).
Definition at67 := fam (nth 67 catalogue []).
Example seven_costs_two :
 length at60 = 7 /\ existsb (fun a=>price at60 a 1) at60=false /\
 submitted at60 2 (0,[6;6])=true.
Proof. vm_compute. repeat split;reflexivity. Qed.
Example eight_needs_choice :
 length at67=8 /\ price at67 (pick at67 0) 0=true /\ price at67 (pick at67 6) 0=false.
Proof. vm_compute. repeat split;reflexivity. Qed.
Definition at59 := fam (nth 59 catalogue []).
Example reject_mutants :
 submitted at59 2 (0,[2])=true /\ submitted at59 2 (0,[0])=false /\
 submitted at59 2 (0,[])=false /\ submitted at59 2 (0,[2;2])=false /\
 submitted at59 2 (7,[])=false /\ submitted at59 2 (0,[7])=false.
Proof. vm_compute. repeat split;reflexivity. Qed.

(* Row 238 (zero based) of the earlier challenge suite. *)
Definition exFam := [4304;28680;736;526;12448;12928;18562;19458;3588;20752;20497;1410;4688;4752;28673;2566;8752;16770;3586;2436;17792;8784;17666;17540;8896;8368;12832;4704;1541;8400;4320;688]%N.
Definition exRoot := bits 688%N.
Definition exF := fam exFam.
Lemma population_regular K : population K=true -> Regular 4 (fam K).
Proof.
 unfold population. cbv zeta. rewrite !andb_true_iff. intros [[U D] Q].
 split;[apply uniformb_correct,U|]. split;[apply distinctb_correct,D|apply no_three,Q].
Qed.
Lemma reg_ex : Regular 4 exF.
Proof. exact (population_regular exFam (eq_refl true <: population exFam = true)). Qed.
Lemma in_ex : In exRoot exF.
Proof. unfold exRoot,exF,exFam,fam. apply in_map. do 31 right;left;reflexivity. Qed.
Lemma exFrame : Frame exRoot 7 9 4 5.
Proof.
 split;[repeat constructor;simpl;intuition congruence|].
 change (SetEq [4;5;7;9] [7;9;4;5]). split;unfold Subset;simpl;intuition.
Qed.
Example ex_ordered : ordered exF exRoot 7 9 4 5 2.
Proof. vm_compute. repeat split;reflexivity. Qed.
Example ex_special : special (raw exF exRoot 7 9 4 5) 2 (ps exF exRoot 7 9 4 5)=true.
Proof. vm_compute. reflexivity. Qed.
Example ex_bound : s exF exRoot 4<=3 /\ s exF exRoot 5<=3.
Proof. exact (proj2 (exception_ok _ _ _ _ _ _ _ reg_ex in_ex exFrame ex_ordered ex_special)). Qed.
Example ex_counts : s exF exRoot 4=2 /\ s exF exRoot 5=0.
Proof. vm_compute;split;reflexivity. Qed.
Example ex_full : encoding exF (weights exF) exRoot.
Proof. exact (encode_root _ _ reg_ex in_ex). Qed.

(* The earlier 40-row product used as a concrete falsifier of 29. *)
Definition P := [4103;8199;4107;8203;4117;8213;4137;8233;4145;8241;4134;8230;4122;8218;4146;8242;4124;8220;4140;8236;4544;8640;4800;8896;5440;9536;6720;10816;7232;11328;6528;10624;5760;9856;7296;11392;5888;9984;6912;11008]%N.
Lemma reg_P : Regular 4 (fam P).
Proof. exact (population_regular P (eq_refl true <: population P=true)). Qed.
Example product_exact : mass (fam P)=40%Z /\ total P=1200%Z.
Proof. vm_compute;split;reflexivity. Qed.
Lemma falsifier K : Regular 4 (fam K) -> (mass (fam K)=40%Z /\ total K=1200%Z) -> ~ (forall F, Uniform 4 F -> Distinct F -> ~ContainsKSunflower 3 F ->
 (tally (fun R=>mass (Meeting R F)) F <= 29 * mass F)%Z).
Proof.
 intros (U&D&N) [A B] E. specialize (E _ U D N). unfold total in B. lia.
Qed.
Theorem fails29 : ~ (forall F, Uniform 4 F -> Distinct F -> ~ContainsKSunflower 3 F ->
 (tally (fun R=>mass (Meeting R F)) F <= 29 * mass F)%Z).
Proof. exact (falsifier P reg_P product_exact). Qed.
Example product48 : (total P <= 48*mass (fam P))%Z.
Proof. unfold total. destruct reg_P as (U&D&N). exact (average48 _ U D N). Qed.
Print Assumptions ex_bound. Print Assumptions ex_full.
Print Assumptions fails29. Print Assumptions product48.
