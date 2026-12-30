Require Export Ceiling Exchange.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope Z_scope.
Theorem floor15 F : Regular 4 F -> length F=69%nat ->
 forall R,In R F -> 15<=mass (miss R F).
Proof.
 intros U D R I. pose proof (per_row54 _ _ U I).
 pose proof (meeting_disjoint_partition R F). unfold mass,miss;lia.
Qed.
Local Open Scope nat_scope.
Theorem reduce_seed F : Regular 4 F -> length F=69 -> seeded F -> eleven F.
Proof.
 intros U L (a&b&c&d&e&P&_).
 apply different_eleven;[exact U|]. exact (shifted _ _ _ _ _ _ U L (floor15 _ U L) P).
Qed.
Theorem eleven_or_thirty F : Regular 4 F -> length F=69 -> large_stable F 30 \/ eleven F.
Proof.
 intros U L;destruct (twelve_or_thirty _ U L) as [I|I];[left;auto|right;apply reduce_seed;auto].
Qed.
Theorem capped_eleven F : Regular 4 F -> length F=69 -> capped F 16 -> bipartite F \/ eleven F.
Proof.
 intros U L H. destruct (capped_pentagon _ U L H) as [I|I];[left;auto|right;apply reduce_seed;auto].
Qed.
Theorem via_eleven :
 (forall L, Regular 4 L -> Intersecting L -> length L=30 -> False) ->
 (forall F, Regular 4 F -> length F=69 -> eleven F -> False) ->
 GAtMost 4 68.
Proof.
 intros T J. apply via_pentagons;auto. intros F U L S;apply (J F U L);apply reduce_seed;auto.
Qed.
