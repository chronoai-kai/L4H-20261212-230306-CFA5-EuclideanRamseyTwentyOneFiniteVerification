import periods.Period60Data
import normalized.Sample12_1
import normalized.Sample60_7
import normalized.Sample15_2
import normalized.Sample6_1
import normalized.Sample60_11
import normalized.Sample60_23
import normalized.Sample60_89
import normalized.Sample60_97
import normalized.Sample12_29

private theorem accepted_exact_60 : ∀ entry ∈ accepted60, tableEntryExact 60 entry := by
  intro entry member
  simp only [accepted60, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 60 5 12 1 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_12_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 60 7 60 7 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_60_7]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 60 8 15 2 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_15_2]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 60 10 6 1 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_6_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 60 11 60 11 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_60_11]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 60 23 60 23 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_60_23]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 60 89 60 89 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_60_89]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 60 97 60 97 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_60_97]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 60 145 12 29 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_12_29]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 60 145 12 29 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 60 155 (by decide) (by decide)
    change ramseyMaxGap ((60 : ℕ) : ℝ) 21 (((145 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_12_29]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 60 97 60 97 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 60 203 (by decide) (by decide)
    change ramseyMaxGap ((60 : ℕ) : ℝ) 21 (((97 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_60_97]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 60 89 60 89 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 60 211 (by decide) (by decide)
    change ramseyMaxGap ((60 : ℕ) : ℝ) 21 (((89 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_60_89]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 60 23 60 23 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 60 277 (by decide) (by decide)
    change ramseyMaxGap ((60 : ℕ) : ℝ) 21 (((23 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_60_23]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 60 11 60 11 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 60 289 (by decide) (by decide)
    change ramseyMaxGap ((60 : ℕ) : ℝ) 21 (((11 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_60_11]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 60 10 6 1 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 60 290 (by decide) (by decide)
    change ramseyMaxGap ((60 : ℕ) : ℝ) 21 (((10 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_6_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 60 8 15 2 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 60 292 (by decide) (by decide)
    change ramseyMaxGap ((60 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_15_2]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 60 7 60 7 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 60 293 (by decide) (by decide)
    change ramseyMaxGap ((60 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_60_7]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 60 5 12 1 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 60 295 (by decide) (by decide)
    change ramseyMaxGap ((60 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_12_1]
    norm_num [maximumGapScale]

theorem certified_period_60 :
    tablePeriodIntervals 60 accepted60 = rationalPeriodIntervals 60 :=
  exact_period_intervals 60 (by decide) accepted60 rejected60
    accepted_exact_60 admissible_60 checked_rejections_60 checked_keys_60
