#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
roots=(Neighbourhoods Pentagon Seventh Transversals Offers Tolls SplitThirty Exterior Trials Moment Quartets Ceiling Exchange Endpoint Crowns Design Petals Crossing Venn Spokes Labels Triangle Wedge Permuter Ranking Scoring FiftyOne Graph51 Multiplicity Corners Fifty Graph50 Slide TenSeeds Partial Islands Thin Branches Witness Grid GridCount GridBase NineSeeds Loads EightSeeds PointPrice LocalToll MarkedCovers PeakSix Short35 Guard Guards13 Residual13 CensusStep CensusNode CensusAdvance CensusWalk Order00 Order01 Order02 Order03 Order04 Order05 Order06 Order07 Order08 Order09 Order10 Order11 Order12 Order13 Order14 Order15 Order16 Order17 Order18 CensusPaths Identify Coverage13 FortySeven Row47 Choice7 CornerCount Tip SixBound SplitPair Bare ThreeTips MustTip Limited CutFour SeventhChoice Seven69 ProjectSix ScreenSix TicketSix PaySix ApplySix TableSix NumberSix NewLabels PivotSix BlocksSix AnchorSix SixChoice Six69 ForcedExterior CutPrice TraceDomain Prices11113a Prices11113b Prices11113c Prices11113d Prices12122a TraceCuts SharedLabels BranchPrice Oriented Anchor11113 Anchor12122 Side0 Side1 Side2 Side3 Side4 Side5 Search11113 Five69 TriadExterior FourExtras QuadBase QuadPrice QuadCharts QuadRows QuadMatch Anchor11122 HeavyPair Bids11122_0 Bids11122_1 Bids11122_2 Bids11122_3 Bids11122_4 Rounds11122 Cases11122 Bids12122_0 Bids12122_1 Bids12122_2 Bids12122_3 Bids12122_4 Bids12122_5 Bids12122_6 Bids12122_7 Bids12122_8 Bids12122_9 Bids12122_10 Bids12122_11 Bids12122_12 Bids12122_13 Bids12122_14 Bids12122_15 Bids12122_16 Bids12122_17 Bids12122_18 Bids12122_19 Bids12122_20 Bids12122_21 Bids12122_22 Bids12122_23 Bids12122_24 Rounds12122 Cases12122 Kill11122 Three69 ThreeAnchors Selected69 TriangleCover Saturated TriPrice11212 TriPrice11112 TriPrice11111 TriLimit11212 TriLimit11112 TriLimit11111 Triangle69 WidthTwo Eighty PathGraph PathGroups PathWheel PathCount PathClean PathProjection PathPairs SeventyNine PathCut TailCross SharedPairs ElevenCut G79Core G79Charge G79Wheel G79Extend G79Choice G79Table G79Count SeventyEight NinePath SparsePath MixedPath Wagner WagnerCharge WagnerPeak WagnerPath Wheel78 TwoWay CostTable CostPath Count78 TenCorner SeventySeven Relay PairLock WTable WRing WBound Reverse77 Five77 Count77 RootTable49 RootShapes49 RootEnds49 RootSearch49 RootSound49 RootMap49 RootCell49 RootPack49 RootAdd49 RootWalk49 Meeting49 AverageTable47 AverageMove47 AverageWalk47 Average47)
audit=(edges69 graph69 induced table_checked Pentagon.classify point_count support_size trace seeds twelve_or_thirty via_pentagons fourth_layer max12 charge_sum dense_graph floor18 capped_pentagon catalogue_covers transversal_min separated_min star_dichotomy intersecting30 Offers.checked rules cut_limit named_star Tolls.toll residual_pairs two_blocks maximum_exception focus30 short_link short_support forced both_points exterior_sum exterior_load test_sound fixed_inputs no_trial meeting_square lower_short upper_short short_window wing_iff near_iff wing_here wing_two wing_pair wing_size wing_common quartet_size same_wing quartet_closure near_sym quartets constant_if_tight no_short18 intersecting_cap17 focus17 ceiling_table lookup_ceiling row_rule single_mark per_row54 meeting54 seedb_spec exchange_at fill_side shift_row next_circuit shifted different_eleven floor15 reduce_seed eleven_or_thirty capped_eleven via_eleven space3_ok space3_total pay_space reserve_sum tight_limit tight_graph dense_eleven if_meeting51 few_table six_points few_hit restore collision tail_size avoids_third forced_hit cross_table cross_result accounting join_rule label_table label_entry all_pairs spread_three reps forbidden_double two_full three_or_more one_full overlap tail_three wedge safe_fork safe_orders quota_bound loss_sound score_sound cap_from_table table51 meeting51 unrestricted69 many_tails one_private multiple fan_arithmetic no_fan inside_corner no_square table50 safe_fan safe_square meeting50 floor19 seven_free replaceable rotate_three ten_types bipartite_or_ten check35 rules35 partial_blocks iso_table isolated_six peak_eight three_left paid_rows paid_transport peak_seven stable35 focus35 both_branches via_ten_and_35 thin_table outside_witness column_le ripe_excludes column_hit ripe_small two_in_three no_grid cross_point host_count host_box low_corner lower_three lower_ten branches69 via_nine_and_35 double_limit paid2 pay_or_eight common_limit count_both load26 pay_sum eight_from_nine unrestricted_branches via_eight_and_35 small_all width1_bound table7 prices_ok pay_subset map_payment force_five constrained_pairs covered_block eliminate_seven only_short intersecting35 reduction69 via_eight_short guard_star guard_count guarded_subfamily checked13 price13 must_escape remaining69 via_coverage_and_eight short_node covered_short past no_core avoids_ok cap_degree fresh_choice next_complete protected screen_keeps walk_covers passes_merge passes_comp finish13 complete_paths reach46 all_ids covered_key ids_sound coverage13 no_intersecting35 iota34 eight69 via_eight table47 total47_bound inc47 one_bonus row47 no_low5 one_three5 width_sym complement_le full_three5 three_limit shared fills3 ae_only miss_cd bound_cd miss_bc bound_bc one_meet tip miss_ab bound_ab split_table split_design need_two support_away takes_one expand_one pair_one touches_a tips_shape tips_nd avoid_cd avoidance tips_in single_ceiling thin_bound cut4_in cut4_thin keep4 cut4_bound exclude11213 decide_seven orbit11213 seven_from_eight upper34 seven69 via_seven vis_width vis_pair vis_pull width_zero avoid_six_ok chain_ok project_core two_ok contains_pull through_four pass_bound meet_bound PaySix.fee_bound bonus_lower upper_six lower_six all6_sound force6 check_enter check_two check_three number6 numbers6 sub_numbers6 add_numbers6 lift_hit stop2 unblock6 stop3 labeled_six rest6_len split6 origin6 plant6 exclude11222 decide_six orbit11222 six_from_seven six69 via_six outside_same duplicated_trace control_contact control_noncontact unpack_hit restrict_labels cut_price check_order_sound projected_row domain_sound trace_cut checked11113a checked11113b checked11113c checked11113d checked12122a certified11113 certified12122 cuts11113 cuts12122 size11113 size12122 force_on edge_overlap slot_unique joined_point forced_point attachment_limits joined_distinct two_slots respects_more justify_hit plan_sound initial_respects decide_cycles orient anchor11113 anchor12122 passed0 passed1 passed2 passed3 passed4 passed5 check_split passed_tree exclude11113 five_from_six five69 refine_five via_five lift_core visible_ne triad_obstruction count_copy extra_misses extras_sum four_extras QuadBase.move_denied QuadBase.lookup_denied QuadBase.traces_in QuadBase.widen_in QuadPrice.bills_upper QuadPrice.surplus_lower QuadPrice.compiled_spec QuadPrice.verify_use_sound QuadPrice.bid_sound QuadPrice.batch4_sound QuadCharts.ready11122 QuadCharts.ready12122 QuadRows.pick_rows QuadRows.four_labels QuadRows.select_four QuadRows.four_coverage QuadMatch.replay4_sound QuadMatch.sweep4_spec QuadMatch.complete4_sound QuadMatch.finish4 Anchor11122.anchor11122 HeavyPair.local_load4 HeavyPair.sum_load4 HeavyPair.heavy_pair Rounds11122.rounds11122 Cases11122.sizes11122 Cases11122.checked11122 Rounds12122.rounds12122 Cases12122.sizes12122 Cases12122.checked12122 Kill11122.denied11122 Kill11122.exclude11122 Kill11122.refine_four Three69.denied12122 Three69.three_choices Three69.three69 Three69.via_three ThreeAnchors.anchor11111 ThreeAnchors.anchor11112 ThreeAnchors.anchor11212 Selected69.selected69 TriangleCover.tri_extend TriangleCover.tri_plant TriangleCover.glue_sound TriangleCover.tri_choose TriangleCover.finish_tri Saturated.triangle_edge Saturated.triple_forces_triangle Saturated.inside_limit TriPrice11212.triangles11212 TriPrice11112.triangles11112 TriPrice11111.triangles11111 TriLimit11212.tri_pass11212 TriLimit11212.limit11212 TriLimit11112.tri_pass11112 TriLimit11112.limit11112 TriLimit11111.tri_pass11111 TriLimit11111.limit11111 Triangle69.triples11111 Triangle69.triples11112 Triangle69.constrain Triangle69.triangle69 Triangle69.via_triangles WidthTwo.copies2_in WidthTwo.cap_copies WidthTwo.three_copies WidthTwo.two_mass WidthTwo.two11111 WidthTwo.two11112 Eighty.disjoint_cap34 Eighty.g4_82 Eighty.surplus_range Eighty.surplus_total Eighty.hits5_bound Eighty.hits5_sum Eighty.initial5 Eighty.replace5 Eighty.charge5_ok Eighty.room5_sum Eighty.payment5 Eighty.maximum5_total Eighty.pentagon81 Eighty.exclude81 Eighty.g4_80 PathGraph.corner_in PathGraph.adjacent_sym PathGraph.deg30 PathGraph.total80 PathGraph.m80 PathGraph.stable34 PathGraph.ap_sym PathGraph.ap_edge PathGraph.ap_dec PathGraph.corner10 PathGraph.exact_top PathGraph.no3 PathGraph.mask8 PathGraph.tight8 PathGraph.forced_yz PathGraph.triples8 PathGraph.impossible8 PathGraph.cross4 PathGraph.no_matching4 PathGroups.hb_ok PathGroups.group_in PathGroups.hconf PathGroups.hedge PathGroups.hpair PathGroups.htotal PathWheel.spin80 PathWheel.partition80 PathWheel.stable_pair PathWheel.occupied80 PathWheel.groups80 PathCount.lack_pos PathCount.avoid_count PathCount.lack_count PathCount.lack_flip PathCount.dir_split PathCount.dir_none PathCount.wheel_sum PathCount.segment80 PathCount.gap80 PathCount.box2 PathCount.box5 PathCount.diag80 PathCount.adjacent_good PathCount.two_good PathClean.prune80 PathClean.clean_count PathClean.cut80 PathClean.keep80 PathClean.rev80 PathClean.side80 PathClean.clean_path PathProjection.meet_witness PathProjection.touch_twice PathProjection.split_side PathProjection.cover_rows PathProjection.cross_meets PathProjection.pair_in_union PathProjection.tiny_union PathProjection.skips80 PathProjection.pair_either PathProjection.no_star80 PathProjection.square_from_path PathProjection.small_square PathPairs.in_bucket PathPairs.positive_mult PathPairs.mult_app PathPairs.six_cap80 PathPairs.tail_two80 PathPairs.opposite_four PathPairs.crossing_zero PathPairs.pair_split80 PathPairs.bucket_cover SeventyNine.pad80 SeventyNine.no_square80 SeventyNine.exclude80 SeventyNine.g4_79 PathCut.left80 PathCut.path_obstruction PathCut.corner_join PathCut.circuit_cut TailCross.pair_cover TailCross.cross_four TailCross.cross_six TailCross.tails_count TailCross.tails_regular TailCross.tails_cross TailCross.complementary_six SharedPairs.split_ge11 SharedPairs.skips_ge21 SharedPairs.no_star_ge21 SharedPairs.shared_support_cap SharedPairs.no_path_ge11 SharedPairs.no_path_11_11_12_11 ElevenCut.upper_bound_4_3_80 ElevenCut.clean11 ElevenCut.path11 ElevenCut.circuit_cut11 G79Core.deg29 G79Core.total79 G79Core.order79 G79Core.independent79 G79Core.link79 G79Core.corner8 G79Core.no3_79 G79Core.gain79_range G79Core.gain79_total G79Core.hits8_bound G79Core.hits8_sum G79Core.gain8_min G79Core.start8 G79Core.close8 G79Charge.pay_pos G79Charge.pay_sum G79Charge.cost79_ok G79Charge.cost79_total G79Charge.no_full8 G79Wheel.opposite79 G79Wheel.no2K2 G79Wheel.hconf79 G79Wheel.hedge79 G79Wheel.hpair79 G79Wheel.htotal79 G79Wheel.partition79 G79Wheel.pair79 G79Wheel.occupied79 G79Wheel.groups79 G79Extend.self79 G79Extend.subfilter79 G79Extend.ten79 G79Extend.one79 G79Extend.vary79 G79Extend.tally_four79 G79Choice.cheap_count G79Choice.choose79 G79Choice.extend79 G79Choice.four_extensions G79Table.table79 G79Table.span79_in G79Table.five79 G79Table.option_count79 G79Table.cover79 G79Count.use79 G79Count.segment79 G79Count.gap79 G79Count.wheel_length79 G79Count.adjacent79 G79Count.selected79 G79Count.no_wheel79 SeventyEight.exclude79 SeventyEight.g4_78 SeventyEight.upper_bound_4_3_79 NinePath.nine_cap NinePath.vary9 NinePath.remove_heavy9 NinePath.heavy_cut9 NinePath.outside9 NinePath.count_pair9 NinePath.drop9 NinePath.keep9 NinePath.trans9 NinePath.four_pairs9 NinePath.path20_26 NinePath.no_16_16_16_15 SparsePath.cheap_point SparsePath.sparse_upper SparsePath.sparse_side SparsePath.sparse_path SparsePath.two_meetings SparsePath.sparse_cut MixedPath.cheap_k_point MixedPath.sparse_upper_k MixedPath.sparse_side_k MixedPath.sparse_path_k MixedPath.k_meetings MixedPath.sparse_cut_k MixedPath.no_independent_corners Wagner.deg28 Wagner.total78 Wagner.order78 Wagner.link78 Wagner.corner6 Wagner.no3_78 Wagner.gain78_range Wagner.gain78_total Wagner.hits_sum78 Wagner.profit8_min Wagner.start78 Wagner.complete78 Wagner.rotate8 Wagner.reflect8 Wagner.credit_pos Wagner.bill_pos Wagner.bill_sum Wagner.replace8 WagnerCharge.credit_hit WagnerCharge.charge78 WagnerCharge.cost_sum78 WagnerCharge.pays8 WagnerCharge.sharp8 WagnerCharge.turn78 WagnerCharge.mirror78 WagnerPeak.pair78 WagnerPeak.focus78 WagnerPeak.attain78 WagnerPeak.maximum78 WagnerPath.tight_hits WagnerPath.corners_flip WagnerPath.join_corner78 WagnerPath.three_count WagnerPath.wide_middle WagnerPath.dominate78 WagnerPath.deficit78 WagnerPath.metering78 WagnerPath.missing78 WagnerPath.no_peak78 Wheel78.opposite78 Wheel78.no2K2_78 Wheel78.hconf78 Wheel78.hedge78 Wheel78.hpair78 Wheel78.htotal78 Wheel78.partition78 Wheel78.pair78 Wheel78.occupied78 Wheel78.groups78 TwoWay.witnesses78 TwoWay.left_over78 TwoWay.covers78 TwoWay.three_into78 TwoWay.two_way_upper TwoWay.limited_sub78 TwoWay.two_way_side TwoWay.two_way_path CostTable.table78 CostTable.span78_in CostTable.five78 CostPath.exact_side78 CostPath.clash78 CostPath.blocked78 CostPath.peel78 CostPath.depth_ready78 CostPath.price_paid78 CostPath.path_choices78 CostPath.to_table78 Count78.segment78 Count78.losses78 Count78.gap78 Count78.obligation78 Count78.sizes78 TenCorner.single78 TenCorner.unique78 TenCorner.free_upper78 TenCorner.common78 TenCorner.avoids78 TenCorner.covers_intersect78 TenCorner.projected_small78 TenCorner.ten_corner78 SeventySeven.apart_points78 SeventySeven.last_impossible78 SeventySeven.ends_impossible78 SeventySeven.exclude78 SeventySeven.g4_77 SeventySeven.upper_bound_4_3_78 Relay.avoid_touch_twice Relay.relay_side Relay.universal_relay PairLock.no_star77 PairLock.no_star_cap77 PairLock.cut_trace77 PairLock.pair_cover77 PairLock.transfer77 PairLock.locked_side77 PairLock.force_bond77 PairLock.no_big_bond77 PairLock.no_double_bond77 WTable.table77 WRing.shift77 WRing.triple77 WRing.circle_join77 WRing.part_join77 WRing.sep_rev77 WRing.sep_cat77 WRing.wings77 WRing.turn77 WRing.get_bands77 WRing.edge_bond77 WRing.pattern_impossible77 WBound.domain77_in WBound.numeric_aux77 WBound.numeric_weights77 WBound.forbid77 WBound.all_adj77 WBound.none_adj77 WBound.degree_ring77 WBound.data77 WBound.exclude_wagner77 Reverse77.private_pair77 Reverse77.reverse_upper77 Reverse77.reverse_cap77 Reverse77.cheap_bound77 Reverse77.tail_base77 Reverse77.tail_step77 Reverse77.max_row77 Reverse77.peel_all77 Reverse77.price_paid77 Five77.price_floor77 Five77.path_choices77 Five77.to_table77 Five77.deg27 Five77.total77 Five77.segment77 Five77.losses77 Five77.gap77 Five77.obligation77 Five77.sizes77 Count77.counts77 Count77.span77_in Count77.entry77 Count77.code_mem77 Count77.classify77 RootTable49.table49 RootShapes49.detect49_left RootShapes49.detect49_mid RootShapes49.detect49_right RootShapes49.detect49_either RootShapes49.detect49_orders RootShapes49.eq6_sound49 RootShapes49.detect49_match RootShapes49.shape_coverage49 RootEnds49.private49 RootEnds49.empty49 RootEnds49.large_edge49 RootEnds49.same_three49 RootEnds49.pay49 RootEnds49.cover_bound49 RootSearch49.all_cases49 RootSound49.root_mem49 RootSound49.proj49 RootSound49.found49 RootSound49.safe_add49 RootSound49.wide_out49 RootSound49.covers_sound49 RootSound49.small_stop49 RootSound49.seen_support49 RootSound49.clear_link49 RootSound49.end_sound49 RootMap49.cancel49 RootMap49.pack_at49 RootMap49.pack_fixed49 RootMap49.map_regular49 RootMap49.map_face49 RootMap49.map_ct49 RootMap49.map_single49 RootMap49.map_same49 RootMap49.equal_ct49 RootMap49.move_root49 RootMap49.pack_suffix49 RootMap49.compress49 RootCell49.join49 RootCell49.lift49 RootCell49.tail_hit49 RootCell49.tail_pair49 RootCell49.meet49 RootCell49.shared49 RootCell49.last49 RootCell49.cell_shape49 RootPack49.fit_two49 RootPack49.fit_three49 RootPack49.present_rev49 RootPack49.swap_bundle49 RootPack49.perm_bundle49 RootPack49.map_present49 RootPack49.map_bundle49 RootPack49.extend49 RootPack49.separate49 RootPack49.triple_dist49 RootPack49.bundle_rows49 RootAdd49.through49 RootAdd49.no_block49 RootAdd49.add_ok49 RootAdd49.base_bundle49 RootAdd49.trace_diff49 RootWalk49.valid_all49 RootWalk49.valid_task49 RootWalk49.tasks49 RootWalk49.walk_sound49 Meeting49.chosen49 Meeting49.missing_count49 Meeting49.plan_counts49 Meeting49.root_total49 Meeting49.direct49 Meeting49.choose_step49 Meeting49.run_root49 Meeting49.exclude50 Meeting49.meeting49 Meeting49.floor49 AverageTable47.cert47 AverageMove47.map_mark47 AverageMove47.carry47 AverageMove47.align47 AverageMove47.no_block47 AverageMove47.add_ok47 AverageWalk47.read_cert47 AverageWalk47.walk_sound47 AverageWalk47.root_total47 AverageWalk47.run47 Average47.limit47 Average47.low47 Average47.reverse47 Average47.block_equal47 Average47.local47 Average47.average47)
python3 finite.py
python3 tickets.py
python3 audit.py
python3 ceiling.py
python3 cells.py
python3 ranking.py
python3 partial_check.py
python3 grid_check.py
python3 point_check.py
python3 rooted13.py
python3 orderly.py
python3 identification.py
python3 boundary.py
python3 mincheck.py
python3 joint_check.py
python3 joint_counts.py
python3 lift_check.py
python3 components7.py
python3 count_six.py
python3 emit_cuts.py
python3 verify_prices.py
python3 emit_branch.py
python3 verify_branch.py
python3 bundle_check.py
python3 emit_quad.py
python3 heavy_check.py
python3 descent_check.py
python3 pivot_check.py
python3 triangle_check.py
python3 price_limit.py
python3 emit_triangles.py
python3 emit_tri_cover.py
python3 verify_global.py
python3 slack11213.py
python3 spaces.py
python3 tensor.py
python3 eighty_check.py
python3 path79.py
python3 eleven.py
python3 g79.py
python3 ninepath.py
python3 sparse.py
python3 coupled.py
python3 wagner.py
python3 mixed.py
python3 g78.py
python3 w77.py
python3 five77.py
python3 frame77.py
python3 root49.py
python3 check_root49.py
python3 average47.py
tmp=$(mktemp -d)
python3 heavy_five.py > "$tmp/heavy.csv"
cmp "$tmp/heavy.csv" ../../results/disjoint-heavy-five.csv
for f in "${roots[@]}"; do
    cp "$f.v" "$tmp/"
done
here=$PWD
args=(-Q "$here/../../proof" '' -Q "$here/../../../../coq" Sunflower)
cd "$tmp"
for f in "${roots[@]}"; do coqc "${args[@]}" "$f.v"; done
python3 "$here/mutations.py" "${args[@]}"
python3 "$here/overlap_controls.py" "${args[@]}"
python3 "$here/branch_controls.py" "${args[@]}"
python3 "$here/guard_controls.py" "${args[@]}"
python3 "$here/coverage_controls.py" "${args[@]}"
python3 "$here/seven_controls.py" "${args[@]}"
python3 "$here/six_controls.py" "${args[@]}"
python3 "$here/price_controls.py" "${args[@]}"
python3 "$here/tree_controls.py" "${args[@]}"
python3 "$here/quad_controls.py" "${args[@]}"
python3 "$here/triangle_controls.py" "${args[@]}"
python3 "$here/path_controls.py" "${args[@]}"
python3 "$here/eleven_controls.py" "${args[@]}"
python3 "$here/g79_controls.py" "${args[@]}"
python3 "$here/nine_controls.py" "${args[@]}"
python3 "$here/sparse_controls.py" "${args[@]}"
python3 "$here/wheel_controls.py" "${args[@]}"
python3 "$here/g78_controls.py" "${args[@]}"
python3 "$here/w77_controls.py" "${args[@]}"
python3 "$here/five77_controls.py" "${args[@]}"
python3 "$here/root49_controls.py" "${args[@]}"
python3 "$here/meeting49_controls.py" "${args[@]}"
python3 "$here/average47_controls.py" "${args[@]}"
{
    echo "Require Import ${roots[*]}."
    for f in "${audit[@]}"; do
        echo "Check $f. Print Assumptions $f."
    done
} > Review.v
coqc "${args[@]}" Review.v | tee review.log
test "$(grep -c '^Closed under the global context' review.log)" = "${#audit[@]}"
coqchk -bytecode-compiler yes "${args[@]}" "${roots[@]}" > kernel.log 2>&1
for f in "${roots[@]}"; do grep -Fx "Checking library: $f" kernel.log; done
grep -Fx 'Modules were successfully checked' kernel.log
echo "Full review and kernel logs in $tmp"
