(** Direct rank-three version. Here the letters are arbitrary distinct
    names. The root is abc, the replacement is bcv, and the i triples
    meeting the root just in a are required to contain w. The remaining
    replacement labels and exterior names are unconstrained. *)
Require Export Obstruction.
Import ListNotations. Local Open Scope nat_scope.

Definition accommodates L D r s i j u :=
 stored L D [7;22]%N /\
 demand L D (3,[0;2]) r /\ demand L D (3,[0;1]) s /\
 demand L D (4,[0;3]) i /\ demand L D (3,[1]) j /\ demand L D (3,[2]) u /\
 demand L D (3,[]) (16-(2+r+s+i+j+u)).

Theorem rooted_nonextension L D r s i j u :
 Regular 3 L -> NoDup D -> length D=5 ->
 r<=1 -> s<=1 -> 2<=i<=3 -> j<=3 -> u<=3 -> 9<=2+r+s+i+j+u ->
 ~accommodates L D r s i j u.
Proof.
 intros U N H A B C E F G (K&P1&P2&P3&P4&P5&P6).
 pose proof (sweep_reject _ _ _ _ _ A B C E F G) as Q.
 assert (Z:continues L D stop) by (intros D' K' J J1 J2;reflexivity).
 pose proof (take_slot _ _ _ _ _ U P1 (take_slot _ _ _ _ _ U P2
   (take_slot _ _ _ _ _ U P3 (take_slot _ _ _ _ _ U P4 (take_slot _ _ _ _ _ U P5
   (take_slot _ _ _ _ _ U P6 Z)))))) as S.
 specialize (S D _ (more D) N K). rewrite H in S.
 unfold root_test in Q. exact (Bool.diff_true_false (eq_trans (eq_sym Q) S)).
Qed.

(** The 17 old tests projected onto the required counts (r,j,u).
    In each s=1 and i=2. For the last test swap the first two split
    neighbours. Repeated projections are intentional. *)
Definition old_starts : list (nat*nat*nat) :=
 [(1,0,3);(1,1,2);(1,1,3);(1,2,2);(1,2,3);(1,3,3);
  (0,1,3);(0,2,2);(0,2,3);(0,3,1);(0,3,2);(0,3,3);
  (1,1,2);(1,1,3);(1,2,2);(1,2,3);(0,2,3)].
Lemma old_limits : forallb (fun t=>let '(r,j,u):=t in
 (r<=?1) && (j<=?3) && (u<=?3) && (9<=?2+r+1+2+j+u)) old_starts=true.
Proof. reflexivity. Qed.
Corollary seventeen_nonextension L D r j u :
 Regular 3 L -> NoDup D -> length D=5 -> In (r,j,u) old_starts ->
 ~accommodates L D r 1 2 j u.
Proof.
 intros G N H I. pose proof old_limits as A.
 rewrite forallb_forall in A. specialize (A _ I). cbv iota zeta in A.
 rewrite !andb_true_iff,!Nat.leb_le in A.
 apply rooted_nonextension;tauto || lia.
Qed.
Print Assumptions seventeen_nonextension.
