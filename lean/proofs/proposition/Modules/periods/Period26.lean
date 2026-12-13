import periods.Period26Data
import normalized.Sample13_1
import normalized.Sample26_3
import normalized.Sample13_5
import normalized.Sample13_21

private theorem accepted_exact_26 : ∀ entry ∈ accepted26, tableEntryExact 26 entry := by
  intro entry member
  simp only [accepted26, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 26 2 13 1 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_13_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 26 3 26 3 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_26_3]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 26 10 13 5 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_13_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 26 42 13 21 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_13_21]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 26 42 13 21 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 26 88 (by decide) (by decide)
    change ramseyMaxGap ((26 : ℕ) : ℝ) 21 (((42 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_13_21]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 26 10 13 5 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 26 120 (by decide) (by decide)
    change ramseyMaxGap ((26 : ℕ) : ℝ) 21 (((10 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_13_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 26 3 26 3 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 26 127 (by decide) (by decide)
    change ramseyMaxGap ((26 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_26_3]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 26 2 13 1 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 26 128 (by decide) (by decide)
    change ramseyMaxGap ((26 : ℕ) : ℝ) 21 (((2 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_13_1]
    norm_num [maximumGapScale]

theorem certified_period_26 :
    tablePeriodIntervals 26 accepted26 = rationalPeriodIntervals 26 :=
  exact_period_intervals 26 (by decide) accepted26 rejected26
    accepted_exact_26 admissible_26 checked_rejections_26 checked_keys_26
