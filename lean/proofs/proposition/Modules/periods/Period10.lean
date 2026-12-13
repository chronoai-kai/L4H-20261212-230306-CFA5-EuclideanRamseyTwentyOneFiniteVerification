import periods.Period10Data

private theorem accepted_exact_10 : ∀ entry ∈ accepted10, tableEntryExact 10 entry := by
  simp [accepted10]

theorem certified_period_10 :
    tablePeriodIntervals 10 accepted10 = rationalPeriodIntervals 10 :=
  exact_period_intervals 10 (by decide) accepted10 rejected10
    accepted_exact_10 admissible_10 checked_rejections_10 checked_keys_10
