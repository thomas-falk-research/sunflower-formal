Require Export ThreeAnchors.
Import ListNotations. Local Open Scope nat_scope.

(** Only the first available shape is needed. Ties between pentagons
    of the same shape are harmless. *)
Definition numbered_three F :=
 (exists g,numbered_for [] F g (seq 0 15) seeds11111) \/
 (exists g,numbered_for one_rep F g (seq 0 14) seeds11112) \/
 (exists g,numbered_for two_reps F g (seq 0 13) seeds11212).

Theorem selected69 F : Regular 4 F -> length F=69 -> numbered_three F.
Proof.
 intros U M.
 destruct (decide_cycles one_rep F) as [(a&b&c&d&e&C&r&I&J)|N].
 - left. destruct I as [I|[]];subst r.
   assert (V:~cycle_in [] F) by (intros (?&?&?&?&?&?&?&[]&_)).
   destruct (anchor11111 F U (orient _ _ _ _ _ _ _ _ _ _ _ U C J) V)
     as (H&g&_&_&K);exists g;auto.
 - right. destruct (decide_cycles two_reps F) as [(a&b&c&d&e&C&r&I&J)|R].
   + left. destruct I as [I|[I|[]]];subst r.
     * exfalso;apply N;exists a,b,c,d,e;split;auto.
       exists [1;1;1;1;1];split;[left;auto|auto].
     * destruct (anchor11112 F U (orient _ _ _ _ _ _ _ _ _ _ _ U C J) N)
         as (H&g&_&_&K);exists g;auto.
   + right. destruct (three_choices _ U M) as (a&b&c&d&e&C&r&I&J).
     destruct I as [I|[I|[I|[]]]];subst r.
     * exfalso;apply R;exists a,b,c,d,e;split;auto.
       exists [1;1;1;1;1];split;[left;auto|auto].
     * exfalso;apply R;exists a,b,c,d,e;split;auto.
       exists [1;1;1;1;2];split;[right;left;auto|auto].
     * destruct (anchor11212 F U (orient _ _ _ _ _ _ _ _ _ _ _ U C J) R)
         as (H&g&_&_&K);exists g;auto.
Qed.
