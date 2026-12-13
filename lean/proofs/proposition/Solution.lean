import Target
import FullIntervalProof
import FullCoverage

theorem wishpool_solution : wishpool_target_prop := by
  change ramseyTwentyOneFiniteVerification
  refine twentyOneFinite_of_rational_certificates (tableAllIntervals acceptedAt) ?_ ?_ ?_
  · rw [certified_table_intervals, rationalScreenIntervals_cast]
  · exact certified_interval_count
  · exact certified_uncovered
