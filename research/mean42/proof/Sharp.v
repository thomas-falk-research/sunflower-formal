(** Sharpness of the special cap and a lower bound on the optimal mean. *)
Require Import Transfer48 Concrete Controls.
Import ListNotations. Local Open Scope nat_scope.
Definition witness := [15;30;43;71;51;83;53;101;89;105;54;102;90;106;29;897;1409;2689;3329;3585;4865;5249;5633;6273;6401;898;1410;2690;3330;3586;4866;5250;5634;6274;6402;24644;41028;49220;24616;41000;49192;24588;40972;49164;24624;41008;49200;24656;41040;49232]%N.
Definition W50 := fam witness.
Definition W41 := fam (firstn 41 witness).
Definition baseRoot := [0;1;2;3].
Lemma W50_regular : Regular 4 W50.
Proof. exact (population_regular witness (eq_refl true <: population witness=true)). Qed.
Lemma W41_regular : Regular 4 W41.
Proof. exact (population_regular (firstn 41 witness)
 (eq_refl true <: population (firstn 41 witness)=true)). Qed.
Lemma W50_root : In baseRoot W50.
Proof. left;reflexivity. Qed.
Lemma W41_root : In baseRoot W41.
Proof. left;reflexivity. Qed.
Lemma base_frame : Frame baseRoot 0 1 2 3.
Proof. split;[repeat constructor;simpl;intuition congruence|apply SetEq_refl]. Qed.
Definition at_limit F :=
 ordered F baseRoot 0 1 2 3 2 /\
 special (raw F baseRoot 0 1 2 3) 2 (ps F baseRoot 0 1 2 3)=true /\
 s F baseRoot 2=3 /\ s F baseRoot 3=3.
Example both41 : at_limit W41.
Proof. unfold at_limit,ordered. vm_compute;repeat split;reflexivity. Qed.
Example both50 : at_limit W50.
Proof. unfold at_limit,ordered. vm_compute;repeat split;reflexivity. Qed.
Example double_bound : s W50 baseRoot 2<=3 /\ s W50 baseRoot 3<=3.
Proof.
 destruct both50 as [O [E _]]. exact (proj2 (exception_ok _ _ _ _ _ _ _ W50_regular W50_root base_frame O E)).
Qed.
Definition smaller_cap := forall F R a b c d,
 Regular 4 F -> In R F -> Frame R a b c d -> ordered F R a b c d 2 ->
 special (raw F R a b c d) 2 (ps F R a b c d)=true ->
 s F R c<=2 \/ s F R d<=2.
Theorem cap_three_sharp : ~ smaller_cap.
Proof.
 intros E. destruct both50 as (O&K&A&B).
 specialize (E _ _ _ _ _ _ W50_regular W50_root base_frame O K). rewrite A,B in E. lia.
Qed.
Example concrete_encoding : encoding W50 (weights W50) baseRoot.
Proof. exact (encode_root _ _ W50_regular W50_root). Qed.
Example root_total : length (Meeting baseRoot W50)=44 /\ gain (weights W50) baseRoot=0%Z.
Proof. vm_compute;split;reflexivity. Qed.
Example mean_data : mass W50=50%Z /\ total witness=1640%Z.
Proof. vm_compute;split;reflexivity. Qed.
Definition mean_le (z:Z) := forall F, Uniform 4 F -> Distinct F -> ~ContainsKSunflower 3 F ->
 (tally (fun R=>mass (Meeting R F)) F <= z * mass F)%Z.
Lemma lower K : Regular 4 (fam K) -> mass (fam K)=50%Z -> total K=1640%Z ->
 forall z, mean_le z -> (33<=z)%Z.
Proof.
 intros (U&D&N) A B z E. specialize (E _ U D N). unfold total in B. rewrite A,B in E. lia.
Qed.
Theorem integer_lower z : mean_le z -> (33<=z)%Z.
Proof. exact (lower witness W50_regular (proj1 mean_data) (proj2 mean_data) z). Qed.
Theorem fails32 : ~ mean_le 32.
Proof. intro E. pose proof (integer_lower _ E). lia. Qed.
Theorem valid48 : mean_le 48.
Proof. exact average48. Qed.
Print Assumptions cap_three_sharp. Print Assumptions double_bound.
Print Assumptions concrete_encoding. Print Assumptions integer_lower.
Print Assumptions fails32. Print Assumptions valid48.
