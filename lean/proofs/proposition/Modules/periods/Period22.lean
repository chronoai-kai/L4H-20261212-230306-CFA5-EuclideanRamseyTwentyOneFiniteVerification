import periods.Period22Data
import normalized.Sample11_1
import normalized.Sample22_3

private theorem accepted_exact_22 : ∀ entry ∈ accepted22, tableEntryExact 22 entry := by
  intro entry member
  simp only [accepted22, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 22 2 11 1 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_11_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 22 3 22 3 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_22_3]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 22 3 22 3 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 22 107 (by decide) (by decide)
    change ramseyMaxGap ((22 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_22_3]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 22 2 11 1 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 22 108 (by decide) (by decide)
    change ramseyMaxGap ((22 : ℕ) : ℝ) 21 (((2 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_11_1]
    norm_num [maximumGapScale]

theorem certified_period_22 :
    tablePeriodIntervals 22 accepted22 = rationalPeriodIntervals 22 :=
  exact_period_intervals 22 (by decide) accepted22 rejected22
    accepted_exact_22 admissible_22 checked_rejections_22 checked_keys_22
