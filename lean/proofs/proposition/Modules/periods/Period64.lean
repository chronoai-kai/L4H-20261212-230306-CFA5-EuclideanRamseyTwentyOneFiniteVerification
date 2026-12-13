import periods.Period64Data
import normalized.Sample64_5
import normalized.Sample32_3
import normalized.Sample64_7
import normalized.Sample8_1
import normalized.Sample64_9
import normalized.Sample64_11
import normalized.Sample16_3
import normalized.Sample64_77
import normalized.Sample64_95
import normalized.Sample32_51
import normalized.Sample64_103

private theorem accepted_exact_64 : ∀ entry ∈ accepted64, tableEntryExact 64 entry := by
  intro entry member
  simp only [accepted64, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 64 5 64 5 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_64_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 64 6 32 3 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_32_3]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 64 7 64 7 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_64_7]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 64 8 8 1 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_8_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 64 9 64 9 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_64_9]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 64 11 64 11 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_64_11]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 64 12 16 3 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_16_3]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 64 77 64 77 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_64_77]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 64 95 64 95 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_64_95]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 64 102 32 51 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_32_51]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 64 103 64 103 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_64_103]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 64 103 64 103 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 64 217 (by decide) (by decide)
    change ramseyMaxGap ((64 : ℕ) : ℝ) 21 (((103 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_64_103]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 64 102 32 51 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 64 218 (by decide) (by decide)
    change ramseyMaxGap ((64 : ℕ) : ℝ) 21 (((102 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_32_51]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 64 95 64 95 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 64 225 (by decide) (by decide)
    change ramseyMaxGap ((64 : ℕ) : ℝ) 21 (((95 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_64_95]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 64 77 64 77 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 64 243 (by decide) (by decide)
    change ramseyMaxGap ((64 : ℕ) : ℝ) 21 (((77 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_64_77]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 64 12 16 3 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 64 308 (by decide) (by decide)
    change ramseyMaxGap ((64 : ℕ) : ℝ) 21 (((12 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_16_3]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 64 11 64 11 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 64 309 (by decide) (by decide)
    change ramseyMaxGap ((64 : ℕ) : ℝ) 21 (((11 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_64_11]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 64 9 64 9 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 64 311 (by decide) (by decide)
    change ramseyMaxGap ((64 : ℕ) : ℝ) 21 (((9 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_64_9]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 64 8 8 1 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 64 312 (by decide) (by decide)
    change ramseyMaxGap ((64 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_8_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 64 7 64 7 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 64 313 (by decide) (by decide)
    change ramseyMaxGap ((64 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_64_7]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 64 6 32 3 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 64 314 (by decide) (by decide)
    change ramseyMaxGap ((64 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_32_3]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 64 5 64 5 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 64 315 (by decide) (by decide)
    change ramseyMaxGap ((64 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_64_5]
    norm_num [maximumGapScale]

theorem certified_period_64 :
    tablePeriodIntervals 64 accepted64 = rationalPeriodIntervals 64 :=
  exact_period_intervals 64 (by decide) accepted64 rejected64
    accepted_exact_64 admissible_64 checked_rejections_64 checked_keys_64
