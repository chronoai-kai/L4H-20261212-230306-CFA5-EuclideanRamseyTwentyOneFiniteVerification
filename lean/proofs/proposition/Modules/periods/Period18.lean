import periods.Period18Data
import normalized.Sample9_1
import normalized.Sample6_1
import normalized.Sample18_29

private theorem accepted_exact_18 : ∀ entry ∈ accepted18, tableEntryExact 18 entry := by
  intro entry member
  simp only [accepted18, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 18 2 9 1 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_9_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 18 3 6 1 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_6_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 18 29 18 29 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_18_29]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 18 29 18 29 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 18 61 (by decide) (by decide)
    change ramseyMaxGap ((18 : ℕ) : ℝ) 21 (((29 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_18_29]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 18 3 6 1 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 18 87 (by decide) (by decide)
    change ramseyMaxGap ((18 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_6_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 18 2 9 1 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 18 88 (by decide) (by decide)
    change ramseyMaxGap ((18 : ℕ) : ℝ) 21 (((2 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_9_1]
    norm_num [maximumGapScale]

theorem certified_period_18 :
    tablePeriodIntervals 18 accepted18 = rationalPeriodIntervals 18 :=
  exact_period_intervals 18 (by decide) accepted18 rejected18
    accepted_exact_18 admissible_18 checked_rejections_18 checked_keys_18
