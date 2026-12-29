Require Import Remaining.

Theorem short_bound F : Regular 4 F -> in_band F ->
 840*(4*mass F-14*mass (points F)) + EXTRA * number_at F (split_points F) 13 <=
 tally (losses11 F) (exceptions F).
Proof.
 intros U B.
 assert (G:forall X,incl X (points F) ->
  840*(tally (Energy.deg F) X-14*mass X) +
  EXTRA * number_at F (filter (splitb F) X) 13 <=
  tally (ext_account F) X+tally (losses11 F) (filter (fun x=>negb (splitb F x)) X)).
 { induction X as [|x X IH];intro J;[reflexivity|].
   specialize (IH (fun a I=>J a (or_intror I))). specialize (J _ (in_eq _ _)).
   unfold number_at in *. cbn [tally filter]. destruct (splitb F x) eqn:E;cbn [negb tally filter].
   - pose proof (ext_account_split _ _ U B J E) as V.
     destruct (length (starF x F)=?13)%nat; unfold mass in *; cbn [length]; lia.
   - pose proof (star_exception _ _ U B J E). unfold mass in *. cbn [length]. lia. }
 specialize (G _ (incl_refl _)). fold (exceptions F) in G.
 rewrite (incidence_budget _ _ U) in G. pose proof (star_total _ U B).
 unfold split_points. lia.
Qed.
Print Assumptions short_bound.
