Require Export TraceDomain Prices11113b Prices11113c Prices11113d Prices12122a.
Import ListNotations. Local Open Scope nat_scope.
Definition book11113 := batch11113a++batch11113b++batch11113c++batch11113d.
Definition book12122 := batch12122a.
Definition cut11113 := map pivot_trace book11113.
Definition cut12122 := map pivot_trace book12122.
Definition live11113 := extra_domain earlier11113 13 seeds11113 cut11113.
Definition live12122 := extra_domain earlier12122 12 seeds12122 cut12122.

Lemma certified11113 : priced earlier11113 13 seeds11113 book11113.
Proof.
 split.
 - unfold book11113. rewrite !forallb_app, checked11113a, checked11113b,
   checked11113c, checked11113d. reflexivity.
 - exact (eq_refl true <: check_order [] book11113=true).
Qed.
Lemma certified12122 : priced earlier12122 12 seeds12122 book12122.
Proof. split;[exact checked12122a|reflexivity]. Qed.
Theorem cuts11113 F H g :
 length H=13 -> label6 H g -> numbered_for earlier11113 F g (seq 0 13) seeds11113 ->
 length F=69 -> omits F g 13 cut11113 /\
 forall r, In r F -> In (pull g r (seq 0 13)) seeds11113 \/ In (pull g r (seq 0 13)) live11113.
Proof. intros D G N M;exact (trace_cut _ _ _ _ _ _ _ D G N M certified11113). Qed.
Theorem cuts12122 F H g :
 length H=12 -> label6 H g -> numbered_for earlier12122 F g (seq 0 12) seeds12122 ->
 length F=69 -> omits F g 12 cut12122 /\
 forall r, In r F -> In (pull g r (seq 0 12)) seeds12122 \/ In (pull g r (seq 0 12)) live12122.
Proof. intros D G N M;exact (trace_cut _ _ _ _ _ _ _ D G N M certified12122). Qed.
Definition exact_pool (before after gone:Family) a b c :=
 (length before=?a) && (length after=?b) && (length gone=?c) &&
 forallb (seedb before) gone && forallb (fun q=>negb (seedb after q)) gone.
Lemma size11113 : exact_pool (extra_domain earlier11113 13 seeds11113 [])
 live11113 cut11113 736 683 53=true.
Proof. vm_compute. reflexivity. Qed.
Lemma size12122 : exact_pool (extra_domain earlier12122 12 seeds12122 [])
 live12122 cut12122 562 559 3=true.
Proof. vm_compute. reflexivity. Qed.
