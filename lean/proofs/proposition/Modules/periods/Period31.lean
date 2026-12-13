import periods.Period31Data
import normalized.Sample31_4
import normalized.Sample31_5
import normalized.Sample31_50

private theorem accepted_exact_31 : ∀ entry ∈ accepted31, tableEntryExact 31 entry := by
  intro entry member
  simp only [accepted31, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 31 4 31 4 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_31_4]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 31 5 31 5 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_31_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 31 50 31 50 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_31_50]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 31 50 31 50 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 31 105 (by decide) (by decide)
    change ramseyMaxGap ((31 : ℕ) : ℝ) 21 (((50 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_31_50]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 31 5 31 5 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 31 150 (by decide) (by decide)
    change ramseyMaxGap ((31 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_31_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 31 4 31 4 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 31 151 (by decide) (by decide)
    change ramseyMaxGap ((31 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_31_4]
    norm_num [maximumGapScale]

theorem certified_period_31 :
    tablePeriodIntervals 31 accepted31 = rationalPeriodIntervals 31 :=
  exact_period_intervals 31 (by decide) accepted31 rejected31
    accepted_exact_31 admissible_31 checked_rejections_31 checked_keys_31
