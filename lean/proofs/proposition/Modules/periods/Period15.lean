import periods.Period15Data

private theorem accepted_exact_15 : ∀ entry ∈ accepted15, tableEntryExact 15 entry := by
  simp [accepted15]

theorem certified_period_15 :
    tablePeriodIntervals 15 accepted15 = rationalPeriodIntervals 15 :=
  exact_period_intervals 15 (by decide) accepted15 rejected15
    accepted_exact_15 admissible_15 checked_rejections_15 checked_keys_15
