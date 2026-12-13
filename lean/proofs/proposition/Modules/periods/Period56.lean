import periods.Period56Data
import normalized.Sample56_5
import normalized.Sample28_3
import normalized.Sample8_1
import normalized.Sample7_1
import normalized.Sample56_9
import normalized.Sample28_5
import normalized.Sample7_8
import normalized.Sample56_83
import normalized.Sample28_45

private theorem accepted_exact_56 : ∀ entry ∈ accepted56, tableEntryExact 56 entry := by
  intro entry member
  simp only [accepted56, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 56 5 56 5 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_56_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 56 6 28 3 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_28_3]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 56 7 8 1 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_8_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 56 8 7 1 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_7_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 56 9 56 9 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_56_9]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 56 10 28 5 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_28_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 56 64 7 8 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_7_8]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 56 83 56 83 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_56_83]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 56 90 28 45 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_28_45]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 56 90 28 45 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 56 190 (by decide) (by decide)
    change ramseyMaxGap ((56 : ℕ) : ℝ) 21 (((90 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_28_45]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 56 83 56 83 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 56 197 (by decide) (by decide)
    change ramseyMaxGap ((56 : ℕ) : ℝ) 21 (((83 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_56_83]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 56 64 7 8 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 56 216 (by decide) (by decide)
    change ramseyMaxGap ((56 : ℕ) : ℝ) 21 (((64 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_7_8]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 56 10 28 5 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 56 270 (by decide) (by decide)
    change ramseyMaxGap ((56 : ℕ) : ℝ) 21 (((10 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_28_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 56 9 56 9 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 56 271 (by decide) (by decide)
    change ramseyMaxGap ((56 : ℕ) : ℝ) 21 (((9 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_56_9]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 56 8 7 1 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 56 272 (by decide) (by decide)
    change ramseyMaxGap ((56 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_7_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 56 7 8 1 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 56 273 (by decide) (by decide)
    change ramseyMaxGap ((56 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_8_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 56 6 28 3 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 56 274 (by decide) (by decide)
    change ramseyMaxGap ((56 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_28_3]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 56 5 56 5 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 56 275 (by decide) (by decide)
    change ramseyMaxGap ((56 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_56_5]
    norm_num [maximumGapScale]

theorem certified_period_56 :
    tablePeriodIntervals 56 accepted56 = rationalPeriodIntervals 56 :=
  exact_period_intervals 56 (by decide) accepted56 rejected56
    accepted_exact_56 admissible_56 checked_rejections_56 checked_keys_56
