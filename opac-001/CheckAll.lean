import OPAC001

/-! Axiom audit: every listed result should depend only on
`propext`, `Classical.choice` and `Quot.sound`. -/

#print axioms OPAC001.card_fiber_eq_of_perm
#print axioms OPAC001.exists_perm_of_card_fiber_eq
#print axioms OPAC001.nonempty_rankCycle_iff
#print axioms OPAC001.card_rankClass_mul
#print axioms OPAC001.dysonRank5_iff
#print axioms OPAC001.dysonRank7_iff
#print axioms OPAC001.valid_of_mem_gen
#print axioms OPAC001.mem_gen_of_valid
#print axioms OPAC001.nodup_gen
#print axioms OPAC001.card_rankClass_eq
#print axioms OPAC001.card_partition_eq
#print axioms OPAC001.card_partition_29
#print axioms OPAC001.card_partition_26
#print axioms OPAC001.rankClass5_29
#print axioms OPAC001.rankClass7_26
#print axioms OPAC001.dysonRank5_upTo
#print axioms OPAC001.dysonRank7_upTo
#print axioms OPAC001.rankCycle5_upTo
#print axioms OPAC001.rankCycle7_upTo
#print axioms OPAC001.lower_bound_ones
#print axioms OPAC001.lower_bound_ones_five
#print axioms OPAC001.lower_bound_ones_seven
#print axioms OPAC001.isStringCert_of_checks
#print axioms OPAC001.dlist_data
#print axioms OPAC001.durf_dlist
#print axioms OPAC001.armOf_dlist
#print axioms OPAC001.legOf_dlist
#print axioms OPAC001.blockPerm_pow
#print axioms OPAC001.rank_blockPerm
#print axioms OPAC001.blockPerm_of_not
#print axioms OPAC001.blockDomain_blockPerm_iff
#print axioms OPAC001.blockDomain_equidistributed
#print axioms OPAC001.card_few_ones
#print axioms OPAC001.card_fixedLarge_mul
#print axioms OPAC001.card_fixed_le
#print axioms OPAC001.fixed_density_zero
#print axioms OPAC001.two_mul_sub_bijective
#print axioms OPAC001.complement_bijective
#print axioms OPAC001.stringCert_5_14
#print axioms OPAC001.stringCert_7_12
#print axioms OPAC001.scan_cmove
#print axioms OPAC001.cmove_cmove
#print axioms OPAC001.cmove_self
#print axioms OPAC001.sum_cmove
#print axioms OPAC001.crystalMove_iterate_self
#print axioms OPAC001.lrank_crystalMove
#print axioms OPAC001.crystalPerm_pow
#print axioms OPAC001.rank_crystalPerm
#print axioms OPAC001.crystalDomain_crystalPerm_iff
#print axioms OPAC001.crystalDomain_equidistributed
#print axioms OPAC001.stage2Perm_pow
#print axioms OPAC001.rank_stage2Perm
#print axioms OPAC001.stage2Domain_iff
#print axioms OPAC001.stage2Domain_equidistributed
#print axioms OPAC001.gMove_iterate_self
#print axioms OPAC001.lrank_gMove
#print axioms OPAC001.gPerm_pow
#print axioms OPAC001.rank_gPerm
#print axioms OPAC001.gDomain_equidistributed
#print axioms OPAC001.tabOK5_2
#print axioms OPAC001.tabOK5_3
#print axioms OPAC001.tabOK7_2
#print axioms OPAC001.tabOK7_3
#print axioms OPAC001.glaisherPerm_pow
#print axioms OPAC001.rank_glaisherPerm
#print axioms OPAC001.glaisherDomain_iff
#print axioms OPAC001.glaisherDomain_equidistributed
#print axioms OPAC001.glaisher_five_equidistributed
#print axioms OPAC001.glaisher_seven_equidistributed
#print axioms OPAC001.glaisherPerm_five_pow
#print axioms OPAC001.glaisherPerm_seven_pow
#print axioms OPAC001.cmove_block
#print axioms OPAC001.crystalPermO_pow
#print axioms OPAC001.rank_crystalPermO
#print axioms OPAC001.gPermS_pow
#print axioms OPAC001.rank_gPermS
#print axioms OPAC001.gsAny_crystalPermO_iff
#print axioms OPAC001.starOrder_adj2
#print axioms OPAC001.starOrder_adj3
#print axioms OPAC001.stabOK5_2
#print axioms OPAC001.stabOK5_3
#print axioms OPAC001.stabOK7_2
#print axioms OPAC001.stabOK7_3
#print axioms OPAC001.starPerm_pow
#print axioms OPAC001.rank_starPerm
#print axioms OPAC001.starDomain_iff
#print axioms OPAC001.starDomain_equidistributed
#print axioms OPAC001.star_five_equidistributed
#print axioms OPAC001.star_seven_equidistributed
#print axioms OPAC001.starPerm_five_pow
#print axioms OPAC001.starPerm_seven_pow
#print axioms OPAC001.rank_topPerm
#print axioms OPAC001.topPerm_pow
#print axioms OPAC001.not_star_of_top
#print axioms OPAC001.rank_fullPerm5
#print axioms OPAC001.fullPerm5_pow
#print axioms OPAC001.fullDomain5_iff
#print axioms OPAC001.full_five_equidistributed
#print axioms OPAC001.rank_topPerm7
#print axioms OPAC001.topPerm7_pow
#print axioms OPAC001.not_sd7_of_top
#print axioms OPAC001.rank_fullPerm7
#print axioms OPAC001.fullPerm7_pow
#print axioms OPAC001.fullDomain7_iff
#print axioms OPAC001.full_seven_equidistributed
#print axioms OPAC001.csrc_fixed
#print axioms OPAC001.c4_fixed
#print axioms OPAC001.c5_fixed
#print axioms OPAC001.rank_carryPerm
#print axioms OPAC001.cycL_pow
#print axioms OPAC001.not_full5_of_cd
#print axioms OPAC001.rank_fullPermC
#print axioms OPAC001.fullPermC_pow
#print axioms OPAC001.fullDomainC_iff
#print axioms OPAC001.fullC_five_equidistributed
#print axioms OPAC001.RankPerm5.equidistributed
#print axioms OPAC001.RankPerm5.addCycle
#print axioms OPAC001.bP0_fixed
#print axioms OPAC001.bR_fixed
#print axioms OPAC001.cycB_disj
#print axioms OPAC001.fullB5_equidistributed
#print axioms OPAC001.fullB5_pow
#print axioms OPAC001.InertFive.not_sd5_iff
#print axioms OPAC001.InertFive.res5_region
#print axioms OPAC001.InertFive.cascade_equidistributed
#print axioms OPAC001.InertFive.cascade_pow
#print axioms OPAC001.InertFive.Eight.cycFact
#print axioms OPAC001.InertFive.Eight.not_sd5_of_sameDom
#print axioms OPAC001.RankPermM.equidistributed
#print axioms OPAC001.RankPermM.addCycle
#print axioms OPAC001.m1_fixed
#print axioms OPAC001.m2a_fixed
#print axioms OPAC001.m2b_fixed
#print axioms OPAC001.full7M_equidistributed
#print axioms OPAC001.full7M_pow
#print axioms OPAC001.InertSeven.cycled72
#print axioms OPAC001.InertSeven.cycled73
#print axioms OPAC001.InertSeven.res7_region
#print axioms OPAC001.InertSeven.not_sd7_iff
#print axioms OPAC001.InertSeven.cycFact
#print axioms OPAC001.InertSeven.rank_samePerm
#print axioms OPAC001.InertSeven.not_sd7_of_sameDom
#print axioms OPAC001.RankPermM.union
#print axioms OPAC001.InertSeven.same_disj
#print axioms OPAC001.InertSeven.full7S_equidistributed
#print axioms OPAC001.InertSeven.full7S_pow
#print axioms OPAC001.InertSeven.famRP
#print axioms OPAC001.InertSeven.famDom_disj
#print axioms OPAC001.InertSeven.famF1_good
#print axioms OPAC001.InertSeven.famF4b_good
#print axioms OPAC001.InertSeven.top7_code
#print axioms OPAC001.InertSeven.casc7_equidistributed
#print axioms OPAC001.InertSeven.casc7_pow
#print axioms OPAC001.conjP_conjP
#print axioms OPAC001.rank_conjP
#print axioms OPAC001.RankPerm5.viaConj
#print axioms OPAC001.RankPerm5.viaConj_total
#print axioms OPAC001.RankPermM.viaConj
#print axioms OPAC001.RankPermM.viaConj_total
#print axioms OPAC001.InertSeven.casc7_total
#print axioms OPAC001.InertFive.casAll8_total
#print axioms OPAC001.InertSeven.Six.cycFact
#print axioms OPAC001.InertSeven.Six.not_sd7_of_sameDom
#print axioms OPAC001.InertSeven.casc7S_equidistributed
#print axioms OPAC001.InertSeven.casc7S_pow
#print axioms OPAC001.InertSeven.casc7S_total
#print axioms OPAC001.stackRP_total
#print axioms OPAC001.equidistributed_of_partner
#print axioms OPAC001.hw_balance
#print axioms OPAC001.equidistributed_iff_hw
#print axioms OPAC001.nonempty_partner_iff
#print axioms OPAC001.HeckeOrbit.hecke_orbit_cancel
#print axioms OPAC001.HeckeFE.fe1_K
#print axioms OPAC001.HeckeFE.fe2_L
#print axioms OPAC001.HeckeFE.alt_L
#print axioms OPAC001.HeckeFE.eq_H18_of_fe1
#print axioms OPAC001.HeckeFE.eq_H20_of_fe2
#print axioms OPAC001.DysonFive.garvan_red
#print axioms OPAC001.DysonFive.pair_pt
#print axioms OPAC001.DysonFive.phi_zero
#print axioms OPAC001.DysonFive.const_of_phi
#print axioms OPAC001.DysonFive.alt_Fk2
#print axioms OPAC001.DysonFive.dysonRank5_of_garvan
#print axioms OPAC001.DysonFive.dysonRank5_of_fe
#print axioms OPAC001.DysonMap.dyson_card
#print axioms OPAC001.DysonMap.dyson_G
#print axioms OPAC001.DysonMap.fe_gen
#print axioms OPAC001.DysonMap.fe1_Fk
#print axioms OPAC001.DysonMap.fe2_Fk
#print axioms OPAC001.DysonMap.dysonRank5
#print axioms OPAC001.HeckeObstruction.coeff_mem
#print axioms OPAC001.HeckeObstruction.not_dvd
#print axioms OPAC001.HeckeObstruction.five_mul
#check @OPAC001.DysonMap.dysonRank5
#print OPAC001.DysonRank5

/-! The formal statements, for review. -/
#check @OPAC001.rank
#check @OPAC001.RankCycle
#check @OPAC001.nonempty_rankCycle_iff
#check @OPAC001.dysonRank5_iff
#check @OPAC001.rankCycle5_upTo
#check @OPAC001.rankCycle7_upTo
#check @OPAC001.lower_bound_ones
#check @OPAC001.lower_bound_ones_five
#check @OPAC001.lower_bound_ones_seven
#check @OPAC001.IsStringCert
#check @OPAC001.blockPerm
#check @OPAC001.BlockDomain
#check @OPAC001.blockPerm_pow
#check @OPAC001.rank_blockPerm
#check @OPAC001.blockPerm_of_not
#check @OPAC001.blockDomain_equidistributed
#check @OPAC001.card_fixed_le
#check @OPAC001.PartitionRatioLimit
#check @OPAC001.fixed_density_zero
#check @OPAC001.complement_bijective
#check @OPAC001.stringCert_5_14
#check @OPAC001.crystalPerm
#check @OPAC001.CrystalDomain
#check @OPAC001.stage2Perm
#check @OPAC001.Stage2Domain
#check @OPAC001.stage2Domain_equidistributed
#check @OPAC001.GTable
#check @OPAC001.gTable52
#check @OPAC001.GLayer
#check @OPAC001.glaisherPerm
#check @OPAC001.GlaisherDomain
#check @OPAC001.glaisher_five_equidistributed
#check @OPAC001.glaisher_seven_equidistributed
#check @OPAC001.STable
#check @OPAC001.starOrder
#check @OPAC001.starPerm
#check @OPAC001.StarDomain
#check @OPAC001.star_five_equidistributed
#check @OPAC001.star_seven_equidistributed
#check @OPAC001.fullPerm5
#check @OPAC001.full_five_equidistributed
#check @OPAC001.fullPerm7
#check @OPAC001.full_seven_equidistributed
#check @OPAC001.carryPerm
#check @OPAC001.fullPermC
#check @OPAC001.fullC_five_equidistributed
#check @OPAC001.RankPerm5.addCycle
#check @OPAC001.fullB5
#check @OPAC001.fullB5_equidistributed
#check @OPAC001.InertFive.cascade_equidistributed
#check @OPAC001.full7M_equidistributed
#check @OPAC001.InertSeven.full7S_equidistributed
#check @OPAC001.InertSeven.casc7_equidistributed

/-! Sanity checks of the rank definition on the five partitions of 4
(ranks 3, 1, 0, -1, -3, as in Dyson's example). -/
example : OPAC001.rank (Nat.Partition.ofMultiset {4}) = 3 := by decide
example : OPAC001.rank (Nat.Partition.ofMultiset {3, 1}) = 1 := by decide
example : OPAC001.rank (Nat.Partition.ofMultiset {2, 2}) = 0 := by decide
example : OPAC001.rank (Nat.Partition.ofMultiset {2, 1, 1}) = -1 := by decide
example : OPAC001.rank (Nat.Partition.ofMultiset {1, 1, 1, 1}) = -3 := by decide
