import periods.Period24Data
import normalized.Sample12_1
import normalized.Sample6_1

private theorem accepted_exact_24 : ∀ entry ∈ accepted24, tableEntryExact 24 entry := by
  intro entry member
  simp only [accepted24, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 24 2 12 1 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_12_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 24 4 6 1 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_6_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 24 4 6 1 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 24 116 (by decide) (by decide)
    change ramseyMaxGap ((24 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_6_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 24 2 12 1 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 24 118 (by decide) (by decide)
    change ramseyMaxGap ((24 : ℕ) : ℝ) 21 (((2 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_12_1]
    norm_num [maximumGapScale]

theorem certified_period_24 :
    tablePeriodIntervals 24 accepted24 = rationalPeriodIntervals 24 :=
  exact_period_intervals 24 (by decide) accepted24 rejected24
    accepted_exact_24 admissible_24 checked_rejections_24 checked_keys_24
