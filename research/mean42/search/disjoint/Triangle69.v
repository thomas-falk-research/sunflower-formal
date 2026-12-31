Require Export Selected69 Saturated TriLimit11111 TriLimit11112 TriLimit11212.
From Sunflower Require Import IotaRate.
Import ListNotations. Local Open Scope nat_scope.

Lemma triples11111 : triple_limit base11111 3.
Proof. apply inside_limit;[exact (eq_refl true <: cells_inside base11111=true)|exact limit11111]. Qed.
Lemma triples11112 : triple_limit base11112 2.
Proof. apply inside_limit;[exact (eq_refl true <: cells_inside base11112=true)|exact limit11112]. Qed.

Definition constrained F c k :=
 exists g, numbered_for (QuadBase.excluded c) F g (seq 0 (QuadBase.prefix c)) (QuadBase.planted c) /\
 (forall P, NoDup P -> incl P (two_cells c) ->
   (forall t, In t P -> hits_tri F g (QuadBase.prefix c) t) -> length P<k) /\
 (cells_inside c=true ->
  forall P, NoDup P -> incl P (two_cells c) ->
    (forall t, In t P ->
      triple_cell F (rmap g (seq 0 (QuadBase.prefix c))) (rmap g t)) -> length P<k).

Lemma constrain F c k : triangle_limit c k -> length F=69 ->
 (exists g, numbered_for (QuadBase.excluded c) F g (seq 0 (QuadBase.prefix c)) (QuadBase.planted c)) ->
 constrained F c k.
Proof.
 intros H M (g&G);exists g;split;auto;split;[exact (H F g M G)|].
 intro I;exact (inside_limit _ _ I H F g M G).
Qed.

Definition triangle_choices F := constrained F base11111 3 \/
 constrained F base11112 2 \/ constrained F base11212 2.

Theorem triangle69 F : Regular 4 F -> length F=69 -> triangle_choices F.
Proof.
 intros U M. destruct (selected69 _ U M) as [A|[B|C]].
 - left;exact (constrain _ _ _ limit11111 M A).
 - right;left;exact (constrain _ _ _ limit11112 M B).
 - right;right;exact (constrain _ _ _ limit11212 M C).
Qed.

Theorem via_triangles :
 (forall F, Regular 4 F -> length F=69 -> triangle_choices F -> three_types F ->
   (forall r, In r F -> 19<=num r F<=34) -> False) -> GAtMost 4 68.
Proof. intro H;apply via_three;intros F U M;apply (H F U M (triangle69 F U M)). Qed.
