import periods.Period30Data
import normalized.Sample15_2
import normalized.Sample6_1

private theorem accepted_exact_30 : ∀ entry ∈ accepted30, tableEntryExact 30 entry := by
  intro entry member
  simp only [accepted30, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 30 4 15 2 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_15_2]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 30 5 6 1 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_6_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 30 5 6 1 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 30 145 (by decide) (by decide)
    change ramseyMaxGap ((30 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_6_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 30 4 15 2 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 30 146 (by decide) (by decide)
    change ramseyMaxGap ((30 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_15_2]
    norm_num [maximumGapScale]

theorem certified_period_30 :
    tablePeriodIntervals 30 accepted30 = rationalPeriodIntervals 30 :=
  exact_period_intervals 30 (by decide) accepted30 rejected30
    accepted_exact_30 admissible_30 checked_rejections_30 checked_keys_30
