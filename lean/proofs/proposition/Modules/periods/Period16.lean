import periods.Period16Data

private theorem accepted_exact_16 : ∀ entry ∈ accepted16, tableEntryExact 16 entry := by
  simp [accepted16]

theorem certified_period_16 :
    tablePeriodIntervals 16 accepted16 = rationalPeriodIntervals 16 :=
  exact_period_intervals 16 (by decide) accepted16 rejected16
    accepted_exact_16 admissible_16 checked_rejections_16 checked_keys_16
