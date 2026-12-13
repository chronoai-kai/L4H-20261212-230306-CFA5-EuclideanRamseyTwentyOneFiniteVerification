import periods.Period59Data
import normalized.Sample59_5
import normalized.Sample59_7
import normalized.Sample59_8
import normalized.Sample59_10
import normalized.Sample59_11
import normalized.Sample59_71
import normalized.Sample59_87
import normalized.Sample59_94
import normalized.Sample59_95
import normalized.Sample59_121

private theorem accepted_exact_59 : ∀ entry ∈ accepted59, tableEntryExact 59 entry := by
  intro entry member
  simp only [accepted59, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 59 5 59 5 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_59_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 59 7 59 7 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_59_7]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 59 8 59 8 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_59_8]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 59 10 59 10 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_59_10]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 59 11 59 11 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_59_11]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 59 71 59 71 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_59_71]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 59 87 59 87 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_59_87]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 59 94 59 94 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_59_94]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 59 95 59 95 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_59_95]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 59 121 59 121 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_59_121]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 59 121 59 121 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 59 174 (by decide) (by decide)
    change ramseyMaxGap ((59 : ℕ) : ℝ) 21 (((121 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_59_121]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 59 95 59 95 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 59 200 (by decide) (by decide)
    change ramseyMaxGap ((59 : ℕ) : ℝ) 21 (((95 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_59_95]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 59 94 59 94 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 59 201 (by decide) (by decide)
    change ramseyMaxGap ((59 : ℕ) : ℝ) 21 (((94 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_59_94]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 59 87 59 87 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 59 208 (by decide) (by decide)
    change ramseyMaxGap ((59 : ℕ) : ℝ) 21 (((87 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_59_87]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 59 71 59 71 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 59 224 (by decide) (by decide)
    change ramseyMaxGap ((59 : ℕ) : ℝ) 21 (((71 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_59_71]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 59 11 59 11 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 59 284 (by decide) (by decide)
    change ramseyMaxGap ((59 : ℕ) : ℝ) 21 (((11 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_59_11]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 59 10 59 10 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 59 285 (by decide) (by decide)
    change ramseyMaxGap ((59 : ℕ) : ℝ) 21 (((10 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_59_10]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 59 8 59 8 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 59 287 (by decide) (by decide)
    change ramseyMaxGap ((59 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_59_8]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 59 7 59 7 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 59 288 (by decide) (by decide)
    change ramseyMaxGap ((59 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_59_7]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 59 5 59 5 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 59 290 (by decide) (by decide)
    change ramseyMaxGap ((59 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_59_5]
    norm_num [maximumGapScale]

theorem certified_period_59 :
    tablePeriodIntervals 59 accepted59 = rationalPeriodIntervals 59 :=
  exact_period_intervals 59 (by decide) accepted59 rejected59
    accepted_exact_59 admissible_59 checked_rejections_59 checked_keys_59
