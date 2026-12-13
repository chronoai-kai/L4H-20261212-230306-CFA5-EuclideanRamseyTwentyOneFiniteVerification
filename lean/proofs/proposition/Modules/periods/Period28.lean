import periods.Period28Data
import normalized.Sample7_1

private theorem accepted_exact_28 : ∀ entry ∈ accepted28, tableEntryExact 28 entry := by
  intro entry member
  simp only [accepted28, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 28 4 7 1 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_7_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 28 4 7 1 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 28 136 (by decide) (by decide)
    change ramseyMaxGap ((28 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_7_1]
    norm_num [maximumGapScale]

theorem certified_period_28 :
    tablePeriodIntervals 28 accepted28 = rationalPeriodIntervals 28 :=
  exact_period_intervals 28 (by decide) accepted28 rejected28
    accepted_exact_28 admissible_28 checked_rejections_28 checked_keys_28
