Require Export FiftyOne Scoring.
Local Open Scope nat_scope.
Theorem meeting51 : MeetingBound 4 51.
Proof. exact (cap_from_table _ _ (safe_orders _ safe_fork) table51). Qed.
Theorem unrestricted69 F : Regular 4 F -> length F=69 -> bipartite F \/ eleven F.
Proof. exact (if_meeting51 meeting51 F). Qed.
