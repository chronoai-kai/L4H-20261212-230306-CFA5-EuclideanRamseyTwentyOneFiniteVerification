import periods.Period36Data
import normalized.Sample12_1
import normalized.Sample9_1
import normalized.Sample36_5
import normalized.Sample6_1
import normalized.Sample18_29

private theorem accepted_exact_36 : ∀ entry ∈ accepted36, tableEntryExact 36 entry := by
  intro entry member
  simp only [accepted36, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 36 3 12 1 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_12_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 36 4 9 1 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_9_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 36 5 36 5 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_36_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 36 6 6 1 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_6_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 36 58 18 29 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_18_29]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 36 58 18 29 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 36 122 (by decide) (by decide)
    change ramseyMaxGap ((36 : ℕ) : ℝ) 21 (((58 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_18_29]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 36 6 6 1 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 36 174 (by decide) (by decide)
    change ramseyMaxGap ((36 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_6_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 36 5 36 5 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 36 175 (by decide) (by decide)
    change ramseyMaxGap ((36 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_36_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 36 4 9 1 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 36 176 (by decide) (by decide)
    change ramseyMaxGap ((36 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_9_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 36 3 12 1 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 36 177 (by decide) (by decide)
    change ramseyMaxGap ((36 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_12_1]
    norm_num [maximumGapScale]

theorem certified_period_36 :
    tablePeriodIntervals 36 accepted36 = rationalPeriodIntervals 36 :=
  exact_period_intervals 36 (by decide) accepted36 rejected36
    accepted_exact_36 admissible_36 checked_rejections_36 checked_keys_36
