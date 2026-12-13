import periods.Period11Data

private theorem accepted_exact_11 : ∀ entry ∈ accepted11, tableEntryExact 11 entry := by
  simp [accepted11]

theorem certified_period_11 :
    tablePeriodIntervals 11 accepted11 = rationalPeriodIntervals 11 :=
  exact_period_intervals 11 (by decide) accepted11 rejected11
    accepted_exact_11 admissible_11 checked_rejections_11 checked_keys_11
