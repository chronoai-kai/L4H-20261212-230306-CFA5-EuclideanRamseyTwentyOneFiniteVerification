import periods.Period12Data

private theorem accepted_exact_12 : ∀ entry ∈ accepted12, tableEntryExact 12 entry := by
  simp [accepted12]

theorem certified_period_12 :
    tablePeriodIntervals 12 accepted12 = rationalPeriodIntervals 12 :=
  exact_period_intervals 12 (by decide) accepted12 rejected12
    accepted_exact_12 admissible_12 checked_rejections_12 checked_keys_12
