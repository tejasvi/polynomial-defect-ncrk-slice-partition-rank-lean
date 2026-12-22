import PaperVII.EveryField

/-! # Axiom check for the Paper VII formalization

Every result should depend only on `propext`, `Classical.choice` and `Quot.sound`. -/

/-! ## Main results -/

#print axioms PaperVII.laurent_rank
#print axioms PaperVII.pencil_rank
#print axioms PaperVII.master_schur
#print axioms PaperVII.master_abstract
#print axioms PaperVII.master_step
#print axioms PaperVII.polyDefect
#print axioms PaperVII.mmaxPolyDefect
#print axioms PaperVII.fifthBound
#print axioms PaperVII.mmaxFifth
#print axioms PaperVII.quarterBound_final
#print axioms PaperVII.mmaxQuarter_final
#print axioms PaperVII.deltaQuarter_final
#print axioms PaperVII.prQuarter_final
#print axioms PaperVII.prQuarter_holds
#print axioms PaperVII.logBound
#print axioms PaperVII.mmaxLogBound
#print axioms PaperVII.ncrk_le_smallBound
#print axioms PaperVII.base5
#print axioms PaperVII.base8
#print axioms PaperVII.smallBounds
#print axioms PaperVII.mmaxSmallBounds
#print axioms PaperVII.pow2Bound
#print axioms PaperVII.mmaxPow2Bound
#print axioms PaperVII.polyDefectField
#print axioms PaperVII.quarterField
#print axioms PaperVII.fifthField
#print axioms PaperVII.logBoundField
#print axioms PaperVII.smallBoundsField
#print axioms PaperVII.pow2BoundField
#print axioms PaperVII.quarterBound
#print axioms PaperVII.mmaxQuarter
#print axioms PaperVII.deltaQuarter
#print axioms PaperVII.prQuarter

/-! ## Every theorem and lemma, by file -/

-- PaperVII/Laurent.lean
#print axioms PaperVII.entry_eq_mulVec_single
#print axioms PaperVII.exists_FE
#print axioms PaperVII.pencil_rank
#print axioms PaperVII.shift_decomp
#print axioms PaperVII.det_blocks_add_X_smul_ne_zero
#print axioms PaperVII.laurent_rank_aux
#print axioms PaperVII.laurent_rank

-- PaperVII/MasterAux.lean
#print axioms PaperVII.finrank_range_le_map_add
#print axioms PaperVII.block_core_gen

-- PaperVII/MasterBlk.lean
#print axioms PaperVII.subLin_apply
#print axioms PaperVII.subLin_comp
#print axioms PaperVII.map_subLin_map
#print axioms PaperVII.mulVec_sum_apply
#print axioms PaperVII.ncrk_le_card_height
#print axioms PaperVII.ncrk_le_card_add_ncrk_tr
#print axioms PaperVII.ncrk_le_card_add_ncrk_bl

-- PaperVII/MasterPt.lean
#print axioms PaperVII.embJ_injective
#print axioms PaperVII.Emat_mulVec_cu
#print axioms PaperVII.A0m_mulVec
#print axioms PaperVII.A1m_mulVec
#print axioms PaperVII.N_mulVec_embJ
#print axioms PaperVII.rank_A0_ge
#print axioms PaperVII.embJ1_injective
#print axioms PaperVII.bhat_core

-- PaperVII/MasterPencil.lean
#print axioms PaperVII.Emat_noncu
#print axioms PaperVII.A_pencil_eq
#print axioms PaperVII.pencil_step
#print axioms PaperVII.blkQ012_B0
#print axioms PaperVII.master_pt

-- PaperVII/MasterSchur.lean
#print axioms PaperVII.rank_le_card_add_rank_inr
#print axioms PaperVII.iotaU_injective
#print axioms PaperVII.iotaY_injective
#print axioms PaperVII.master_schur

-- PaperVII/Adapt.lean
#print axioms PaperVII.exists_adapted
#print axioms PaperVII.card_eq_of_mul_eq_one
#print axioms PaperVII.Pulls.trans
#print axioms PaperVII.pulls_transport

-- PaperVII/MasterAbs1.lean
#print axioms PaperVII.realized
#print axioms PaperVII.diag_mul_mul
#print axioms PaperVII.map_sub21_transport
#print axioms PaperVII.map_sub12r_transport
#print axioms PaperVII.cover_QQ
#print axioms PaperVII.comp_kab

-- PaperVII/MasterAbs.lean
#print axioms PaperVII.single_inl_eq
#print axioms PaperVII.mul3_entry
#print axioms PaperVII.adapt_exists
#print axioms PaperVII.realized_eq
#print axioms PaperVII.master_abstract

-- PaperVII/Step1.lean
#print axioms PaperVII.finrank_ge_of_kill
#print axioms PaperVII.quot_block

-- PaperVII/Step2.lean
#print axioms PaperVII.core_normalized
#print axioms PaperVII.master_step

-- PaperVII/LogArith.lean
#print axioms PaperVII.Ulog_of_lt
#print axioms PaperVII.Ulog_of_ge
#print axioms PaperVII.log_lt_self
#print axioms PaperVII.four_le_log
#print axioms PaperVII.log_succ_le
#print axioms PaperVII.log_double
#print axioms PaperVII.log_double_succ
#print axioms PaperVII.H17s_values_0_31
#print axioms PaperVII.Ulog_small
#print axioms PaperVII.Ulog_lt_succ
#print axioms PaperVII.Ulog_strictMono
#print axioms PaperVII.Ulog_le_iff
#print axioms PaperVII.Ulog_lt_iff
#print axioms PaperVII.Ulog_double_succ
#print axioms PaperVII.Ulog_double
#print axioms PaperVII.Ulog_le_two_mul
#print axioms PaperVII.Ulog_def_ge
#print axioms PaperVII.Ulog_def_small
#print axioms PaperVII.Ulog_values
#print axioms PaperVII.two_mul_lt_two_pow

-- PaperVII/LogBound.lean
#print axioms PaperVII.Ulog_cases
#print axioms PaperVII.case_m4
#print axioms PaperVII.case_m5
#print axioms PaperVII.case_m6a
#print axioms PaperVII.case_m6b
#print axioms PaperVII.case_big
#print axioms PaperVII.even_contra

-- PaperVII/PaperIIIBase.lean
#print axioms PaperVII.crk_eq_paperIII
#print axioms PaperVII.ncrk_eq_paperIII
#print axioms PaperVII.base5
#print axioms PaperVII.base8
#print axioms PaperVII.crk_le_ncrk'

-- PaperVII/SmallRanks.lean
#print axioms PaperVII.smallBound_values
#print axioms PaperVII.smallBound_le_succ
#print axioms PaperVII.smallBound_mono
#print axioms PaperVII.smallBound_coarse
#print axioms PaperVII.smallBound_one
#print axioms PaperVII.smallBound_dbl
#print axioms PaperVII.isBase_cases
#print axioms PaperVII.smallBound_le_Ulog
#print axioms PaperVII.realized_le
#print axioms PaperVII.ncrk_le_dbl
#print axioms PaperVII.inner_14
#print axioms PaperVII.inner_16
#print axioms PaperVII.inner_17a
#print axioms PaperVII.inner_17b
#print axioms PaperVII.inner_17c
#print axioms PaperVII.inner_20
#print axioms PaperVII.innerFacts_of
#print axioms PaperVII.rmin_of_table
#print axioms PaperVII.special_14
#print axioms PaperVII.special_16
#print axioms PaperVII.special_17
#print axioms PaperVII.special_20
#print axioms PaperVII.ncrk_le_smallBound_aux
#print axioms PaperVII.ncrk_le_smallBound

-- PaperVII/LogMain.lean
#print axioms PaperVII.ncrk_le_Ulog_aux
#print axioms PaperVII.ncrk_le_Ulog
#print axioms PaperVII.logBound
#print axioms PaperVII.mmaxLogBound

-- PaperVII/PolyStep.lean
#print axioms PaperVII.gF_nonneg
#print axioms PaperVII.F_mono
#print axioms PaperVII.g_ge
#print axioms PaperVII.g_eq
#print axioms PaperVII.poly_contra

-- PaperVII/PolyMain.lean
#print axioms PaperVII.ncrk_le_two_mul_sub_one
#print axioms PaperVII.defect_induction

-- PaperVII/PolyExplicit.lean
#print axioms PaperVII.root_le_of_le_pow
#print axioms PaperVII.le_root_of_pow_le
#print axioms PaperVII.thr_mono
#print axioms PaperVII.inv4
#print axioms PaperVII.inv5
#print axioms PaperVII.thr_quarter
#print axioms PaperVII.thr_fifth
#print axioms PaperVII.u_le_quarter
#print axioms PaperVII.u_le_fifth
#print axioms PaperVII.H58_mono
#print axioms PaperVII.H4_mono
#print axioms PaperVII.H58_rec
#print axioms PaperVII.H4_rec
#print axioms PaperVII.ncrk_le_H58
#print axioms PaperVII.ncrk_le_H4
#print axioms PaperVII.root_bound
#print axioms PaperVII.base_quarter
#print axioms PaperVII.base_fifth
#print axioms PaperVII.quarterBound
#print axioms PaperVII.fifthBound

-- PaperVII/PolyGeneral.lean
#print axioms PaperVII.alphaStar_lt_one
#print axioms PaperVII.half_rpow_gt
#print axioms PaperVII.thr_exists
#print axioms PaperVII.polyDefect_aux
#print axioms PaperVII.polyDefect
#print axioms PaperVII.mmax_le_of_defect
#print axioms PaperVII.deltaM_ge_of_mmax
#print axioms PaperVII.mmaxPolyDefect
#print axioms PaperVII.deltaQuarter
#print axioms PaperVII.mmaxQuarter
#print axioms PaperVII.mmaxFifth

-- PaperVII/PRBound.lean
#print axioms PaperVII.deltaM_le_two_mul
#print axioms PaperVII.prQuarter

-- PaperVII/Final.lean
#print axioms PaperVII.quarterBound_final
#print axioms PaperVII.mmaxQuarter_final
#print axioms PaperVII.deltaQuarter_final
#print axioms PaperVII.prQuarter_final
#print axioms PaperVII.prQuarter_holds

-- PaperVII/Thm12TwoSmall.lean
#print axioms PaperVII.smallBound_c5
#print axioms PaperVII.coarse_of_c5
#print axioms PaperVII.ncrk_c5
#print axioms PaperVII.ncrk_coarse
#print axioms PaperVII.realized_c5
#print axioms PaperVII.realized_coarse
#print axioms PaperVII.realized_table
#print axioms PaperVII.rmin_small
#print axioms PaperVII.innerFacts2_of
#print axioms PaperVII.inner2_18
#print axioms PaperVII.inner2_24
#print axioms PaperVII.inner2_26
#print axioms PaperVII.inner2_30
#print axioms PaperVII.inner2_32
#print axioms PaperVII.special_18
#print axioms PaperVII.special_24
#print axioms PaperVII.special_26
#print axioms PaperVII.special_30
#print axioms PaperVII.special_32
#print axioms PaperVII.smallBounds
#print axioms PaperVII.mmaxSmallBounds

-- PaperVII/Thm12TwoPow.lean
#print axioms PaperVII.log_pow_sub_two
#print axioms PaperVII.log_pow_add_one
#print axioms PaperVII.two_pow_ge
#print axioms PaperVII.thirtytwo_le_two_pow
#print axioms PaperVII.ncrk_le_below_pow2
#print axioms PaperVII.ncrk_le_pow2_sub_one
#print axioms PaperVII.ncrk_lt_pow2
#print axioms PaperVII.ncrk_le_pow2_add_one
#print axioms PaperVII.realized_lt_pow2
#print axioms PaperVII.realized_below_pow2
#print axioms PaperVII.realized_pow2_add_one
#print axioms PaperVII.special_64
#print axioms PaperVII.pow2_core_big
#print axioms PaperVII.pow2_core_6
#print axioms PaperVII.pow2_core_7
#print axioms PaperVII.pow2_core_8
#print axioms PaperVII.pow2_core
#print axioms PaperVII.pow2_step
#print axioms PaperVII.pow2_all
#print axioms PaperVII.pow2Bound
#print axioms PaperVII.mmaxPow2Bound

-- PaperVII/EveryField.lean
#print axioms PaperVII.ncrk_eq_bc
#print axioms PaperVII.sliceRank_le_and_rankBar
#print axioms PaperVII.defectBoundField_of
#print axioms PaperVII.sliceDefectBound_of
#print axioms PaperVII.polyDefectField
#print axioms PaperVII.quarterField
#print axioms PaperVII.fifthField
#print axioms PaperVII.logBoundField
#print axioms PaperVII.smallBoundsField
#print axioms PaperVII.pow2BoundField
