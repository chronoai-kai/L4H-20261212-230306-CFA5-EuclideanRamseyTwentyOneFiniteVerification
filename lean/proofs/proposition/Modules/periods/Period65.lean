import periods.Period65Data
import normalized.Sample13_1
import normalized.Sample65_6
import normalized.Sample65_7
import normalized.Sample65_8
import normalized.Sample65_9
import normalized.Sample65_11
import normalized.Sample65_12
import normalized.Sample13_5
import normalized.Sample65_74
import normalized.Sample13_15
import normalized.Sample5_6
import normalized.Sample65_96
import normalized.Sample5_8
import normalized.Sample13_21
import normalized.Sample65_157

private theorem accepted_exact_65 : ∀ entry ∈ accepted65, tableEntryExact 65 entry := by
  intro entry member
  simp only [accepted65, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 65 5 13 1 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_13_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 65 6 65 6 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_65_6]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 65 7 65 7 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_65_7]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 65 8 65 8 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_65_8]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 65 9 65 9 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_65_9]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 65 11 65 11 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_65_11]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 65 12 65 12 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_65_12]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 65 25 13 5 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_13_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 65 74 65 74 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_65_74]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 65 75 13 15 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_13_15]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 65 78 5 6 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_5_6]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 65 96 65 96 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_65_96]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 65 104 5 8 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_5_8]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 65 105 13 21 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_13_21]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 65 157 65 157 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_65_157]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 65 157 65 157 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 65 168 (by decide) (by decide)
    change ramseyMaxGap ((65 : ℕ) : ℝ) 21 (((157 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_65_157]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 65 105 13 21 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 65 220 (by decide) (by decide)
    change ramseyMaxGap ((65 : ℕ) : ℝ) 21 (((105 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_13_21]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 65 104 5 8 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 65 221 (by decide) (by decide)
    change ramseyMaxGap ((65 : ℕ) : ℝ) 21 (((104 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_5_8]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 65 96 65 96 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 65 229 (by decide) (by decide)
    change ramseyMaxGap ((65 : ℕ) : ℝ) 21 (((96 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_65_96]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 65 78 5 6 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 65 247 (by decide) (by decide)
    change ramseyMaxGap ((65 : ℕ) : ℝ) 21 (((78 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_5_6]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 65 75 13 15 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 65 250 (by decide) (by decide)
    change ramseyMaxGap ((65 : ℕ) : ℝ) 21 (((75 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_13_15]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 65 74 65 74 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 65 251 (by decide) (by decide)
    change ramseyMaxGap ((65 : ℕ) : ℝ) 21 (((74 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_65_74]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 65 25 13 5 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 65 300 (by decide) (by decide)
    change ramseyMaxGap ((65 : ℕ) : ℝ) 21 (((25 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_13_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 65 12 65 12 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 65 313 (by decide) (by decide)
    change ramseyMaxGap ((65 : ℕ) : ℝ) 21 (((12 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_65_12]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 65 11 65 11 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 65 314 (by decide) (by decide)
    change ramseyMaxGap ((65 : ℕ) : ℝ) 21 (((11 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_65_11]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 65 9 65 9 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 65 316 (by decide) (by decide)
    change ramseyMaxGap ((65 : ℕ) : ℝ) 21 (((9 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_65_9]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 65 8 65 8 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 65 317 (by decide) (by decide)
    change ramseyMaxGap ((65 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_65_8]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 65 7 65 7 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 65 318 (by decide) (by decide)
    change ramseyMaxGap ((65 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_65_7]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 65 6 65 6 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 65 319 (by decide) (by decide)
    change ramseyMaxGap ((65 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_65_6]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 65 5 13 1 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 65 320 (by decide) (by decide)
    change ramseyMaxGap ((65 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_13_1]
    norm_num [maximumGapScale]

theorem certified_period_65 :
    tablePeriodIntervals 65 accepted65 = rationalPeriodIntervals 65 :=
  exact_period_intervals 65 (by decide) accepted65 rejected65
    accepted_exact_65 admissible_65 checked_rejections_65 checked_keys_65
