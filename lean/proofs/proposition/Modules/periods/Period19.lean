import periods.Period19Data

private theorem accepted_exact_19 : ∀ entry ∈ accepted19, tableEntryExact 19 entry := by
  simp [accepted19]

theorem certified_period_19 :
    tablePeriodIntervals 19 accepted19 = rationalPeriodIntervals 19 :=
  exact_period_intervals 19 (by decide) accepted19 rejected19
    accepted_exact_19 admissible_19 checked_rejections_19 checked_keys_19
