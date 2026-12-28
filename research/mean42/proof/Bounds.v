(** Endpoints for the five remaining maximum degrees. *)
Require Export Integer.
Import ListNotations. Local Open Scope Z_scope.
Lemma slots16_valid : certified_table slots16 16 0 276 56036=true.
Proof. exact (eq_refl true <: certified_table slots16 16 0 276 56036=true). Qed.
Theorem cap16 F : Regular 4 F -> length F=69%nat -> capped F 16 ->
 total_meetings F<=3105.
Proof.
 intros U L C . destruct (odd_total _ U L) as (p&E).
 pose proof (table_bound F slots16 16 0 276 56036 U L C ltac:(lia) ltac:(lia) slots16_valid). lia.
Qed.
Check cap16. Print Assumptions cap16.
Lemma slots17_valid : certified_table slots17 17 0 276 59456=true.
Proof. exact (eq_refl true <: certified_table slots17 17 0 276 59456=true). Qed.
Theorem cap17 F : Regular 4 F -> length F=69%nat -> capped F 17 ->
 total_meetings F<=3295.
Proof.
 intros U L C . destruct (odd_total _ U L) as (p&E).
 pose proof (table_bound F slots17 17 0 276 59456 U L C ltac:(lia) ltac:(lia) slots17_valid). lia.
Qed.
Check cap17. Print Assumptions cap17.
Lemma excess16_valid : certified_table excess16 16 1 239 50868=true.
Proof. exact (eq_refl true <: certified_table excess16 16 1 239 50868=true). Qed.
Theorem support16 F : Regular 4 F -> length F=69%nat -> capped F 16 ->
 37<=mass (points F) -> total_meetings F<=2895.
Proof.
 intros U L C S. destruct (odd_total _ U L) as (p&E).
 pose proof (table_bound F excess16 16 1 239 50868 U L C ltac:(lia) ltac:(lia) excess16_valid). lia.
Qed.
Check support16. Print Assumptions support16.
Lemma excess17_valid : certified_table excess17 17 1 227 50840=true.
Proof. exact (eq_refl true <: certified_table excess17 17 1 227 50840=true). Qed.
Theorem support17 F : Regular 4 F -> length F=69%nat -> capped F 17 ->
 49<=mass (points F) -> total_meetings F<=2893.
Proof.
 intros U L C S. destruct (odd_total _ U L) as (p&E).
 pose proof (table_bound F excess17 17 1 227 50840 U L C ltac:(lia) ltac:(lia) excess17_valid). lia.
Qed.
Check support17. Print Assumptions support17.
Lemma excess18_valid : certified_table excess18 18 1 215 50628=true.
Proof. exact (eq_refl true <: certified_table excess18 18 1 215 50628=true). Qed.
Theorem support18 F : Regular 4 F -> length F=69%nat -> capped F 18 ->
 61<=mass (points F) -> total_meetings F<=2881.
Proof.
 intros U L C S. destruct (odd_total _ U L) as (p&E).
 pose proof (table_bound F excess18 18 1 215 50628 U L C ltac:(lia) ltac:(lia) excess18_valid). lia.
Qed.
Check support18. Print Assumptions support18.
Lemma excess19_valid : certified_table excess19 19 1 206 50904=true.
Proof. exact (eq_refl true <: certified_table excess19 19 1 206 50904=true). Qed.
Theorem support19 F : Regular 4 F -> length F=69%nat -> capped F 19 ->
 70<=mass (points F) -> total_meetings F<=2897.
Proof.
 intros U L C S. destruct (odd_total _ U L) as (p&E).
 pose proof (table_bound F excess19 19 1 206 50904 U L C ltac:(lia) ltac:(lia) excess19_valid). lia.
Qed.
Check support19. Print Assumptions support19.
Lemma excess20_valid : certified_table excess20 20 1 195 50838=true.
Proof. exact (eq_refl true <: certified_table excess20 20 1 195 50838=true). Qed.
Theorem support20 F : Regular 4 F -> length F=69%nat -> capped F 20 ->
 81<=mass (points F) -> total_meetings F<=2893.
Proof.
 intros U L C S. destruct (odd_total _ U L) as (p&E).
 pose proof (table_bound F excess20 20 1 195 50838 U L C ltac:(lia) ltac:(lia) excess20_valid). lia.
Qed.
Check support20. Print Assumptions support20.
Definition residual F :=
 Regular 4 F /\ length F=69%nat /\ capped F 20 /\
 (exists x, In x (points F) /\ 16<=deg F x) /\
 mass (points F)<=80 /\
 (capped F 19 -> mass (points F)<=69) /\
 (capped F 18 -> mass (points F)<=60) /\
 (capped F 17 -> mass (points F)<=48 /\ total_meetings F<=3295) /\
 (capped F 16 -> mass (points F)<=36 /\ total_meetings F<=3105) /\
 2899<=total_meetings F<=3311.
Theorem remaining_cases F : Regular 4 F -> length F=69%nat ->
 42*mass F < total_meetings F -> residual F.
Proof.
 intros U L E. pose proof (all_degrees _ U) as C.
 destruct (odd_total _ U L) as (p&Q).
 assert (M:mass F=69) by (unfold mass;rewrite L;auto).
 assert (G:total_meetings F<=48*mass F) by (destruct U as (A&B&D);apply average48;auto).
 unfold residual. split;[exact U|]. split;[exact L|]. split;[assumption|].
 split;[apply necessary_high;auto|].
 split;[pose proof (support20 F U L C);lia|].
 split;[intro K;pose proof (support19 F U L K);lia|].
 split;[intro K;pose proof (support18 F U L K);lia|].
 split;[intro K;pose proof (support17 F U L K);pose proof (cap17 F U L K);lia|].
 split;[intro K;pose proof (support16 F U L K);pose proof (cap16 F U L K);lia|lia].
Qed.
Theorem exact_reduction : mean42_at69 <-> forall F, ~residual F.
Proof.
 split.
 - intros V F H. pose proof (proj1 H) as U. pose proof (proj1 (proj2 H)) as L.
   specialize (V F U L). destruct H as (_&_&_&_&_&_&_&_&_&H).
   unfold mass in V. rewrite L in V;lia.
 - intros W F U L. destruct (Z_le_gt_dec (total_meetings F) (42*mass F));auto.
   exfalso. apply (W F). apply remaining_cases;auto;lia.
Qed.
Check remaining_cases. Print Assumptions remaining_cases.
Check exact_reduction. Print Assumptions exact_reduction.
