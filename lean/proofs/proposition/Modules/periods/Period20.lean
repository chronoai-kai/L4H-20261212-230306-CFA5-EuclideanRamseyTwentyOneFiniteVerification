import periods.Period20Data

private theorem accepted_exact_20 : ∀ entry ∈ accepted20, tableEntryExact 20 entry := by
  simp [accepted20]

theorem certified_period_20 :
    tablePeriodIntervals 20 accepted20 = rationalPeriodIntervals 20 :=
  exact_period_intervals 20 (by decide) accepted20 rejected20
    accepted_exact_20 admissible_20 checked_rejections_20 checked_keys_20
