(** Assign each proved constant directly to a separately specified type.
    In particular there is no tactic that can derive a weaker claim here. *)
Require Expected Slack Eleven Further NamedSixteen.
From Coq Require Import ZArith List. Local Open Scope Z_scope.
Definition point_and_row : Expected.equality MixABook.pay4 := Slack.zero_slack.
Definition exact_fee : Expected.price15 MixAOrder.local15 900 := Slack.tight15.
Definition whole_row : Expected.all_exceptional MixAOrder.charge := Slack.tight_whole.
Definition both_parts : Expected.components MixABook.pay4 := Slack.tight_blocks.
Definition score_at_69 : Expected.price_test 43992 := Eleven.marked_limit.
Definition no_tight : forall F, ~Expected.tight F := Eleven.tight_impossible.
Definition exclude_ten : Expected.forbidden 10 := Eleven.no_ten.
Definition lower_limit : Expected.minimum 11 := Eleven.at_least_eleven.
Definition arbitrary_support : Expected.through 10 := Eleven.mean_with_ten.
Definition spectrum : Expected.exact_spectrum := NamedSixteen.spectrum16.
Definition degree_ranges : Expected.ranges := Further.eleven_mixed.
Definition remaining_mean : Expected.unresolved Further.further_frontier := Further.further_reduction.
Definition reduction_68 : Expected.conditional Further.further_frontier := Further.conditional_further68.

(** Even a weakening is a specification change. These tests check type
    agreement only. They do not decide truth of the altered statements. *)
Fail Definition lower_changed : Expected.minimum 10 := Eleven.at_least_eleven.
Fail Definition fee_changed : Expected.price15 MixAOrder.local15 901 := Slack.tight15.
Fail Definition shifted_threshold : Expected.price_test 43989 := Eleven.marked_limit.
Fail Definition narrowed_mean : Expected.through 9 := Eleven.mean_with_ten.
Fail Definition silently_restricted : forall F, Expected.family4 F -> length F=69%nat ->
 Expected.band F -> Expected.size (Expected.support F)=18 -> Expected.size (Expected.exceptional F)<=10 ->
 Expected.meet_total F<=42*Expected.size F := Eleven.mean_with_ten.
Fail Definition omit_intersecting :
 (forall F, ~Further.further_frontier F) -> Expected.final_bound := Further.conditional_further68.
