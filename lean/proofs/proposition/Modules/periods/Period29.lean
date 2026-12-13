import periods.Period29Data
import normalized.Sample29_3
import normalized.Sample29_4
import normalized.Sample29_5
import normalized.Sample29_11
import normalized.Sample29_35
import normalized.Sample29_43
import normalized.Sample29_70

private theorem accepted_exact_29 : ∀ entry ∈ accepted29, tableEntryExact 29 entry := by
  intro entry member
  simp only [accepted29, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 29 3 29 3 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_29_3]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 29 4 29 4 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_29_4]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 29 5 29 5 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_29_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 29 11 29 11 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_29_11]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 29 35 29 35 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_29_35]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 29 43 29 43 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_29_43]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 29 70 29 70 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_29_70]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 29 70 29 70 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 29 75 (by decide) (by decide)
    change ramseyMaxGap ((29 : ℕ) : ℝ) 21 (((70 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_29_70]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 29 43 29 43 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 29 102 (by decide) (by decide)
    change ramseyMaxGap ((29 : ℕ) : ℝ) 21 (((43 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_29_43]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 29 35 29 35 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 29 110 (by decide) (by decide)
    change ramseyMaxGap ((29 : ℕ) : ℝ) 21 (((35 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_29_35]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 29 11 29 11 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 29 134 (by decide) (by decide)
    change ramseyMaxGap ((29 : ℕ) : ℝ) 21 (((11 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_29_11]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 29 5 29 5 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 29 140 (by decide) (by decide)
    change ramseyMaxGap ((29 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_29_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 29 4 29 4 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 29 141 (by decide) (by decide)
    change ramseyMaxGap ((29 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_29_4]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 29 3 29 3 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 29 142 (by decide) (by decide)
    change ramseyMaxGap ((29 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_29_3]
    norm_num [maximumGapScale]

theorem certified_period_29 :
    tablePeriodIntervals 29 accepted29 = rationalPeriodIntervals 29 :=
  exact_period_intervals 29 (by decide) accepted29 rejected29
    accepted_exact_29 admissible_29 checked_rejections_29 checked_keys_29
