import periods.Period48Data
import normalized.Sample12_1
import normalized.Sample8_1
import normalized.Sample48_7
import normalized.Sample6_1
import normalized.Sample16_3
import normalized.Sample48_71
import normalized.Sample12_29

private theorem accepted_exact_48 : ∀ entry ∈ accepted48, tableEntryExact 48 entry := by
  intro entry member
  simp only [accepted48, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 48 4 12 1 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_12_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 48 6 8 1 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_8_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 48 7 48 7 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_48_7]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 48 8 6 1 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_6_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 48 9 16 3 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_16_3]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 48 71 48 71 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_48_71]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 48 116 12 29 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_12_29]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 48 116 12 29 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 48 124 (by decide) (by decide)
    change ramseyMaxGap ((48 : ℕ) : ℝ) 21 (((116 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_12_29]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 48 71 48 71 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 48 169 (by decide) (by decide)
    change ramseyMaxGap ((48 : ℕ) : ℝ) 21 (((71 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_48_71]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 48 9 16 3 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 48 231 (by decide) (by decide)
    change ramseyMaxGap ((48 : ℕ) : ℝ) 21 (((9 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_16_3]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 48 8 6 1 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 48 232 (by decide) (by decide)
    change ramseyMaxGap ((48 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_6_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 48 7 48 7 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 48 233 (by decide) (by decide)
    change ramseyMaxGap ((48 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_48_7]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 48 6 8 1 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 48 234 (by decide) (by decide)
    change ramseyMaxGap ((48 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_8_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 48 4 12 1 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 48 236 (by decide) (by decide)
    change ramseyMaxGap ((48 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_12_1]
    norm_num [maximumGapScale]

theorem certified_period_48 :
    tablePeriodIntervals 48 accepted48 = rationalPeriodIntervals 48 :=
  exact_period_intervals 48 (by decide) accepted48 rejected48
    accepted_exact_48 admissible_48 checked_rejections_48 checked_keys_48
