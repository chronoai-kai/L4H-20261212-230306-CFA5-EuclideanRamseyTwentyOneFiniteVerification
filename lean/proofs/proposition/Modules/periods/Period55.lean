import periods.Period55Data
import normalized.Sample11_1
import normalized.Sample55_6
import normalized.Sample55_7
import normalized.Sample55_8
import normalized.Sample55_9
import normalized.Sample11_2
import normalized.Sample55_21
import normalized.Sample55_63
import normalized.Sample55_81
import normalized.Sample55_133
import normalized.Sample55_134

private theorem accepted_exact_55 : ∀ entry ∈ accepted55, tableEntryExact 55 entry := by
  intro entry member
  simp only [accepted55, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 55 5 11 1 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_11_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 55 6 55 6 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_55_6]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 55 7 55 7 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_55_7]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 55 8 55 8 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_55_8]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 55 9 55 9 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_55_9]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 55 10 11 2 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_11_2]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 55 21 55 21 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_55_21]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 55 63 55 63 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_55_63]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 55 81 55 81 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_55_81]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 55 133 55 133 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_55_133]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 55 134 55 134 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_55_134]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 55 134 55 134 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 55 141 (by decide) (by decide)
    change ramseyMaxGap ((55 : ℕ) : ℝ) 21 (((134 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_55_134]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 55 133 55 133 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 55 142 (by decide) (by decide)
    change ramseyMaxGap ((55 : ℕ) : ℝ) 21 (((133 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_55_133]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 55 81 55 81 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 55 194 (by decide) (by decide)
    change ramseyMaxGap ((55 : ℕ) : ℝ) 21 (((81 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_55_81]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 55 63 55 63 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 55 212 (by decide) (by decide)
    change ramseyMaxGap ((55 : ℕ) : ℝ) 21 (((63 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_55_63]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 55 21 55 21 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 55 254 (by decide) (by decide)
    change ramseyMaxGap ((55 : ℕ) : ℝ) 21 (((21 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_55_21]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 55 10 11 2 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 55 265 (by decide) (by decide)
    change ramseyMaxGap ((55 : ℕ) : ℝ) 21 (((10 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_11_2]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 55 9 55 9 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 55 266 (by decide) (by decide)
    change ramseyMaxGap ((55 : ℕ) : ℝ) 21 (((9 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_55_9]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 55 8 55 8 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 55 267 (by decide) (by decide)
    change ramseyMaxGap ((55 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_55_8]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 55 7 55 7 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 55 268 (by decide) (by decide)
    change ramseyMaxGap ((55 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_55_7]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 55 6 55 6 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 55 269 (by decide) (by decide)
    change ramseyMaxGap ((55 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_55_6]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 55 5 11 1 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 55 270 (by decide) (by decide)
    change ramseyMaxGap ((55 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_11_1]
    norm_num [maximumGapScale]

theorem certified_period_55 :
    tablePeriodIntervals 55 accepted55 = rationalPeriodIntervals 55 :=
  exact_period_intervals 55 (by decide) accepted55 rejected55
    accepted_exact_55 admissible_55 checked_rejections_55 checked_keys_55
