import periods.Period9Data
import normalized.Sample9_1

private theorem accepted_exact_9 : ∀ entry ∈ accepted9, tableEntryExact 9 entry := by
  intro entry member
  simp only [accepted9, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 9 1 9 1 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_9_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 9 1 9 1 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 9 44 (by decide) (by decide)
    change ramseyMaxGap ((9 : ℕ) : ℝ) 21 (((1 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_9_1]
    norm_num [maximumGapScale]

theorem certified_period_9 :
    tablePeriodIntervals 9 accepted9 = rationalPeriodIntervals 9 :=
  exact_period_intervals 9 (by decide) accepted9 rejected9
    accepted_exact_9 admissible_9 checked_rejections_9 checked_keys_9
