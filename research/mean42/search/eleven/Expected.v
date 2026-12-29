(** Independent public statements. Import only the original set-family
    definitions and the old finite sum, with no search or pricing imports. *)
From Coq Require Import List ZArith Bool.
From Sunflower Require Import Sets Sunflower Spread Intersecting.
Require Import WeightedRoot.
Import ListNotations. Local Open Scope Z_scope.

Definition family4 F :=
 Uniform 4 F /\ Distinct F /\ ~ ContainsKSunflower 3 F.
Definition size {A} (X:list A) := Z.of_nat (length X).
Definition support F := nodup Nat.eq_dec (concat F).
Definition incident F x := filter (memb x) F.
Definition band F := forall x, In x (support F) -> 13<=size (incident F x)<=16.
Definition hits Y D := filter (fun A=>negb (disjointb Y A)) D.
Definition separated F x :=
 let L:=link [x] F in
 forallb (fun Y=>let D:=hits Y L in
   forallb (fun A=>forallb (fun B=>negb (disjointb A B)) D) D) L.
Definition exceptional F := filter (fun x=>negb (separated F x)) (support F).
Definition count F d :=
 size (filter (fun x=>Nat.eqb (length (incident F x)) d) (exceptional F)).
Definition degrees F := (count F 13,count F 14,count F 15,count F 16).
Definition meet_total F := tally (fun R=>size (hits R F)) F.
Definition tight F := family4 F /\ length F=69%nat /\ band F /\
 size (support F)=18 /\ degrees F=(0,0,8,2).

Definition minimum (n:Z) := forall F, family4 F -> length F=69%nat -> band F ->
 size (support F)=18 -> n<=size (exceptional F).
Definition through (n:Z) := forall F, family4 F -> length F=69%nat -> band F ->
 size (exceptional F)<=n -> meet_total F<=42*size F.
Definition forbidden (n:Z) := forall F, family4 F -> length F=69%nat -> band F ->
 size (support F)=18 -> size (exceptional F)=n -> False.
Definition price_test threshold := forall F, family4 F -> length F=69%nat -> band F ->
 size (support F)=18 ->
 threshold<=3084*count F 13+4284*count F 14+4341*count F 15+4572*count F 16.
Definition ranges := forall F, family4 F -> length F=69%nat -> band F ->
 size (support F)=18 -> size (exceptional F)=11 ->
 count F 13<=1 /\ count F 14<=5 /\ 1<=count F 15<=9 /\ 1<=count F 16<=7.

Definition payfn := Family -> list nat -> nat -> Z.
Definition equality (pay:payfn) := forall F, tight F ->
 (forall x, In x (support F) ->
   tally (fun R=>pay F R x) (incident F x) +
   (if separated F x then 0 else
    let d:=length (incident F x) in
    if (d<=?13)%nat then 960 else if (d=?15)%nat then 1500
    else if (d=?14)%nat then 1680 else 1200)
   -600*(size (incident F x)-14)=0) /\
 (forall R, In R F -> tally (pay F R) R=0).
Definition price15 (fee:payfn) cap := forall F x, tight F ->
 In x (support F) -> separated F x=false -> length (incident F x)=15%nat ->
 tally (fun R=>fee F R x) (incident F x)=cap.
Definition all_exceptional (fee:payfn) := forall F R x, tight F -> In R F ->
 forallb (fun y=>negb (separated F y)) R=true -> In x R -> fee F R x=0.
Definition components (pay:payfn) := forall F x A, tight F ->
 separated F x=true -> In A F -> In x A ->
 let p:=fun R=>disjointb (setminus A [x]) (setminus R [x]) in
 let C:=filter p (incident F x) in
 let D:=filter (fun R=>negb (p R)) (incident F x) in
 tally (fun R=>pay F R x) C=600*(size C-7)-0 /\
 tally (fun R=>pay F R x) D=600*(size D-7)-0.

Definition exact_spectrum := forall F x, family4 F -> size (support F)=18 ->
 In x (support F) -> size (incident F x)=16 -> separated F x=false ->
 In (map (fun d=>length (filter (fun y=>Z.eqb (Z.of_nat d) (size (incident (link [x] F) y)))
       (setminus (support F) [x]))) [0;1;2;3;4;5;6]%nat)
    [[4;2;1;0;6;4;0];[5;0;2;0;6;4;0];[7;0;0;0;6;0;4]]%nat.

Definition unresolved (P:Family->Prop) :=
 (forall F, family4 F -> length F=69%nat -> meet_total F<=42*size F) <->
 (forall F, ~P F).
Definition intersecting27 := forall F, Uniform 4 F -> Distinct F -> Intersecting F ->
 ~ContainsKSunflower 3 F -> (length F<=27)%nat.
Definition final_bound := forall F, Uniform 4 F -> Distinct F ->
 ~ContainsKSunflower 3 F -> (length F<=68)%nat.
Definition conditional (P:Family->Prop) :=
 intersecting27 -> (forall F,~P F) -> final_bound.
