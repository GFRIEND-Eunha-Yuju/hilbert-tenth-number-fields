import HilbertTenth

#print HilbertTenth.GenusOneCurveInput
#print HilbertTenth.GenusOneSolubilityOracle
#print HilbertTenth.D2Task
#print HilbertTenth.D2PlusTask
#print HilbertTenth.HeightTorsorTask
#print HilbertTenth.ParameterDescription.solutionSet_eq_range
#print HilbertTenth.ParameterDescription.infinite_solutions
#print HilbertTenth.Theorem43Data
#print HilbertTenth.Theorem53Data
#print HilbertTenth.Theorem72Data

#print axioms HilbertTenth.theorem43_relative
#print axioms HilbertTenth.theorem53_conditional
#print axioms HilbertTenth.theorem72_conditional

#print axioms HilbertTenth.SelmerRank.compute_eq
#print axioms HilbertTenth.SelmerRank.tight_iff_finite
#print axioms HilbertTenth.SelmerRank.reaches_iff
#print axioms HilbertTenth.RationalSelmer.compute_eq
#print axioms HilbertTenth.RationalSelmer.scan_unique
#print axioms HilbertTenth.BoundedCoordinates.cover
#print axioms HilbertTenth.HeightEnumeration.exact_image
#print axioms HilbertTenth.HeightEnumeration.exact_absolute
#print axioms HilbertTenth.HeightEnumeration.exact_original
#print axioms HilbertTenth.HeightEnumeration.complete
#print axioms HilbertTenth.GaussianDiagonal.counterexample
#print axioms HilbertTenth.IntegralPairFilter.solve_complete
#print axioms HilbertTenth.FiniteDiscovery.mem_discover_iff
#print axioms HilbertTenth.RootInequality.d2_hasNew_iff
#print axioms HilbertTenth.RootInequality.certificate_complete
#print axioms HilbertTenth.EquationCode.testPoints_encode
#print axioms HilbertTenth.MonicInput.table_spec
#print axioms HilbertTenth.MonicInput.hb
#print axioms HilbertTenth.RootInequality.d2FiniteHeight_spec
#print axioms HilbertTenth.NonsquareSearch.d2_systemOracle_iff
#print axioms HilbertTenth.SquareTest.test_eq_true_iff
#print axioms HilbertTenth.BoundedIntegral.exact_original
#print axioms HilbertTenth.FiniteSystemDiscovery.complete
#print axioms HilbertTenth.SelmerExact.Exact.atLevel_comap

-- Separate Theorem 4.3 product targets for the manuscript.
#check HilbertTenth.HeightTorsorProduct
#check HilbertTenth.HeightRankProduct
#check HilbertTenth.Theorem43HeightTorsorData
#check HilbertTenth.Theorem43HeightRankData
#check HilbertTenth.theorem43_height_torsor_relative
#check HilbertTenth.theorem43_height_rank_relative
#check HilbertTenth.theorem43_height_torsor_certified
#check HilbertTenth.theorem43_height_rank_certified
#print axioms HilbertTenth.theorem43_height_torsor_relative
#print axioms HilbertTenth.theorem43_height_rank_relative
#print axioms HilbertTenth.theorem43_height_torsor_certified
#print axioms HilbertTenth.theorem43_height_rank_certified

#check HilbertTenth.BoundedFiniteEnumeration
#check HilbertTenth.BoundedFiniteEnumeration.candidates
#check HilbertTenth.BoundedFiniteEnumeration.mem_candidates_iff
#check HilbertTenth.BoundedFiniteEnumeration.output
#check HilbertTenth.BoundedFiniteEnumeration.candidates_nodup
#print axioms HilbertTenth.BoundedFiniteEnumeration.mem_candidates_iff
#print axioms HilbertTenth.BoundedFiniteEnumeration.output
