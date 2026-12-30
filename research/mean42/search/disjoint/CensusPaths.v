Require Export CensusWalk.
Require Import Order00 Order01 Order02 Order03 Order04 Order05 Order06 Order07 Order08 Order09 Order10 Order11 Order12 Order13 Order14 Order15 Order16 Order17 Order18.
Import ListNotations. Local Open Scope nat_scope.
Definition leaves13 : list (list N) :=
 ends01 ++ ends02 ++ ends03 ++ ends04 ++ ends05 ++ ends06 ++ ends07 ++ ends08 ++ ends09 ++ ends10 ++ ends11 ++ ends12 ++ ends13 ++ ends14 ++ ends15 ++ ends16 ++ ends17 ++ ends18.
Theorem complete_paths : passes13 13 [[]] leaves13.
Proof.
 apply (passes_comp 5 8 _ ends00 _).
 - exact (walk_covers _ _ _ compute00).
 - change (passes13 8 (starts01 ++ starts02 ++ starts03 ++ starts04 ++ starts05 ++ starts06 ++ starts07 ++ starts08 ++ starts09 ++ starts10 ++ starts11 ++ starts12 ++ starts13 ++ starts14 ++ starts15 ++ starts16 ++ starts17 ++ starts18) leaves13).
   unfold leaves13.
   apply passes_merge;[exact (walk_covers _ _ _ compute01)|].
   apply passes_merge;[exact (walk_covers _ _ _ compute02)|].
   apply passes_merge;[exact (walk_covers _ _ _ compute03)|].
   apply passes_merge;[exact (walk_covers _ _ _ compute04)|].
   apply passes_merge;[exact (walk_covers _ _ _ compute05)|].
   apply passes_merge;[exact (walk_covers _ _ _ compute06)|].
   apply passes_merge;[exact (walk_covers _ _ _ compute07)|].
   apply passes_merge;[exact (walk_covers _ _ _ compute08)|].
   apply passes_merge;[exact (walk_covers _ _ _ compute09)|].
   apply passes_merge;[exact (walk_covers _ _ _ compute10)|].
   apply passes_merge;[exact (walk_covers _ _ _ compute11)|].
   apply passes_merge;[exact (walk_covers _ _ _ compute12)|].
   apply passes_merge;[exact (walk_covers _ _ _ compute13)|].
   apply passes_merge;[exact (walk_covers _ _ _ compute14)|].
   apply passes_merge;[exact (walk_covers _ _ _ compute15)|].
   apply passes_merge;[exact (walk_covers _ _ _ compute16)|].
   apply passes_merge;[exact (walk_covers _ _ _ compute17)|].
   exact (walk_covers _ _ _ compute18).
Qed.
Theorem reach46 G : short6 G -> length G=13 -> exists K,In K leaves13 /\ Covered G (fam K).
Proof. exact (finish13 _ complete_paths G). Qed.
