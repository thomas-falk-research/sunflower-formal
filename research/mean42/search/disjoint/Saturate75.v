(** All classes have size at least nine. A position of degree 29
    produces two incompatible bonds at distance two. *)
Require Export Cells75.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.

Lemma impossible_high75 F a b c d x y z t : at75 F -> full8 F a b c d x y z t ->
 mass (miss a F)<=28.
Proof.
 intros U P0. destruct (Z_le_dec (mass (miss a F)) 28);auto. exfalso.
 pose proof (all_wings75 _ _ _ _ _ _ _ _ _ U P0) as K.
 apply (pattern_impossible77 _ _ _ _ _ _ _ _ K).
 unfold pattern77,strong77,wide77.
 rewrite !orb_true_iff,!andb_true_iff,!orb_true_iff,!andb_true_iff,!Z.leb_le.
 left;left;split;[|right].
 all: try clear K.
 all: pose proof (rotate8 _ _ _ _ _ _ _ _ _ P0) as P1.
 all: pose proof (rotate8 _ _ _ _ _ _ _ _ _ P1) as P2.
 all: pose proof (rotate8 _ _ _ _ _ _ _ _ _ P2) as P3.
 all: pose proof (rotate8 _ _ _ _ _ _ _ _ _ P3) as P4.
 all: pose proof (rotate8 _ _ _ _ _ _ _ _ _ P4) as P5.
 all: pose proof (rotate8 _ _ _ _ _ _ _ _ _ P5) as P6.
 all: pose proof (rotate8 _ _ _ _ _ _ _ _ _ P6) as P7.
 all: pose proof (size75 _ _ _ _ _ _ _ _ _ U P0).
 all: pose proof (size75 _ _ _ _ _ _ _ _ _ U P1).
 all: pose proof (size75 _ _ _ _ _ _ _ _ _ U P2).
 all: pose proof (size75 _ _ _ _ _ _ _ _ _ U P3).
 all: pose proof (size75 _ _ _ _ _ _ _ _ _ U P4).
 all: pose proof (size75 _ _ _ _ _ _ _ _ _ U P5).
 all: pose proof (size75 _ _ _ _ _ _ _ _ _ U P6).
 all: pose proof (size75 _ _ _ _ _ _ _ _ _ U P7).
 all: destruct P0 as [P _];open_frame8 P;apply (floor75 _ _ U) in A,B,C,D,X,Y,Z,T;lia.
Qed.

Theorem no_full75 F a b c d x y z t : at75 F -> full8 F a b c d x y z t -> False.
Proof.
 intros U P0.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P0) as P1.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P1) as P2.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P2) as P3.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P3) as P4.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P4) as P5.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P5) as P6.
 pose proof (rotate8 _ _ _ _ _ _ _ _ _ P6) as P7.
 assert (E:tally (eight_hits a b c d x y z t) F=3*mass F).
 { apply tally_const. exact (exact_hits75 _ _ _ _ _ _ _ _ _ U P0). }
 rewrite hits_sum78,(order75 _ U) in E.
 pose proof (impossible_high75 _ _ _ _ _ _ _ _ _ U P0).
 pose proof (impossible_high75 _ _ _ _ _ _ _ _ _ U P1).
 pose proof (impossible_high75 _ _ _ _ _ _ _ _ _ U P2).
 pose proof (impossible_high75 _ _ _ _ _ _ _ _ _ U P3).
 pose proof (impossible_high75 _ _ _ _ _ _ _ _ _ U P4).
 pose proof (impossible_high75 _ _ _ _ _ _ _ _ _ U P5).
 pose proof (impossible_high75 _ _ _ _ _ _ _ _ _ U P6).
 pose proof (impossible_high75 _ _ _ _ _ _ _ _ _ U P7).
 unfold profit8,gain78 in E;lia.
Qed.
