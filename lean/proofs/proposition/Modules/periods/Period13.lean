import periods.Period13Data
import normalized.Sample13_1
import normalized.Sample13_5
import normalized.Sample13_21

private theorem accepted_exact_13 : ∀ entry ∈ accepted13, tableEntryExact 13 entry := by
  intro entry member
  simp only [accepted13, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 13 1 13 1 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_13_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 13 5 13 5 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_13_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 13 21 13 21 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_13_21]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 13 21 13 21 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 13 44 (by decide) (by decide)
    change ramseyMaxGap ((13 : ℕ) : ℝ) 21 (((21 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_13_21]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 13 5 13 5 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 13 60 (by decide) (by decide)
    change ramseyMaxGap ((13 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_13_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 13 1 13 1 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 13 64 (by decide) (by decide)
    change ramseyMaxGap ((13 : ℕ) : ℝ) 21 (((1 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_13_1]
    norm_num [maximumGapScale]

theorem certified_period_13 :
    tablePeriodIntervals 13 accepted13 = rationalPeriodIntervals 13 :=
  exact_period_intervals 13 (by decide) accepted13 rejected13
    accepted_exact_13 admissible_13 checked_rejections_13 checked_keys_13
