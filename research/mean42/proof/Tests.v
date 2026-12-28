Require Import Bounds Sharp Concrete Controls.
Import ListNotations. Local Open Scope Z_scope.
(* Construct actual four-families, joining two catalogue blocks at point 0. *)
Definition representative i := nth i catalogue [].
Definition cone a b := (map (fun x=>N.lor 1 (N.shiftl x 1)) (representative a) ++
                         map (fun x=>N.lor 1 (N.shiftl x 9)) (representative b))%N.
Definition f15 := fam (cone 63 68).
Definition f16 := fam (cone 68 68).
Lemma safe15 : Regular 4 f15.
Proof. exact (population_regular _ (eq_refl true <: population (cone 63 68)=true)). Qed.
Lemma safe16 : Regular 4 f16.
Proof. exact (population_regular _ (eq_refl true <: population (cone 68 68)=true)). Qed.
Example endpoint15 : deg f15 0=15 /\ peakZ f15 0=8 /\
 value f15 0=2883 /\ ordered (Lx 0 f15)=112.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example endpoint16 : deg f16 0=16 /\ peakZ f16 0=8 /\
 value f16 0=3284 /\ ordered (Lx 0 f16)=128.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem false_extension :
 ~ (forall F x,Regular 4 F -> deg F x<=16 -> 15*value F x<=2883*deg F x).
Proof.
 intro H. destruct endpoint16 as (D&_&E&_).
 specialize (H f16 0%nat safe16 ltac:(lia)). rewrite E,D in H;lia.
Qed.
Example coefficient_four_fails :
 let H:=fam (representative 59) in let d:=deg H 5 in
 pairsum token H + toll d=377 /\ pairsum token H + 4*d*(3-d)>377.
Proof. vm_compute;split;reflexivity || discriminate. Qed.
Example concrete50 : total_meetings W50=1640 /\ T W50=200 /\
  tally (value W50) (points W50) = 18*1640+2*50 /\
  mass (Meeting baseRoot W50)>42.
Proof. vm_compute;repeat split;reflexivity || discriminate. Qed.
Example broken_transition :
 certified_table (0::0::0::skipn 3 slots16) 16 0 276 56036=false.
Proof. vm_compute;reflexivity. Qed.
Example wrong_terminal : certified_table slots16 16 0 276 56035=false.
Proof. vm_compute;reflexivity. Qed.
(* Histogram controls only. The equality of all these aggregate numbers
   does not give a way to identify the individual rows of the stars. *)
Example histogram15 :
  18*15+6=4*69 /\ 18*2883+13*6*6=18*2901+2*69+6 /\
  18*2883+(15*6*6-25*6)=18*2897+2*69.
Proof. repeat split;reflexivity. Qed.
Example histogram16 :
  let M:=3009 in let D:=12*15*15+6*16*16 in let S:=12*112+6*128 in
  let t:=192 in let p:=636 in
  12*15+6*16=4*69 /\ 12*30+6*36=3*t /\
  M=69+S+p+t /\ 2*M+2*69+t=D+S /\
  18*M+2*69=12*value f15 0+6*value f16 0 /\
  69*69-M=2*876 /\ 42*69<M<=48*69.
Proof. destruct endpoint15 as (_&_&E&_). destruct endpoint16 as (_&_&G&_).
 cbv zeta. rewrite E,G;lia. Qed.
Print Assumptions safe15. Print Assumptions safe16.
Print Assumptions endpoint15. Print Assumptions endpoint16.
Print Assumptions false_extension. Print Assumptions coefficient_four_fails.
Print Assumptions concrete50. Print Assumptions broken_transition.
Print Assumptions wrong_terminal. Print Assumptions histogram15.
Print Assumptions histogram16.
