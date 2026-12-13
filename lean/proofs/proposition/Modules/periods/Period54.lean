import periods.Period54Data
import normalized.Sample54_5
import normalized.Sample9_1
import normalized.Sample54_7
import normalized.Sample6_1
import normalized.Sample27_5
import normalized.Sample27_31
import normalized.Sample54_65
import normalized.Sample27_40
import normalized.Sample27_43
import normalized.Sample18_29

private theorem accepted_exact_54 : ∀ entry ∈ accepted54, tableEntryExact 54 entry := by
  intro entry member
  simp only [accepted54, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 54 5 54 5 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_54_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 54 6 9 1 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_9_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 54 7 54 7 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_54_7]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 54 9 6 1 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_6_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 54 10 27 5 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_27_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 54 62 27 31 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_27_31]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 54 65 54 65 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_54_65]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 54 80 27 40 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_27_40]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 54 86 27 43 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_27_43]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 54 87 18 29 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_18_29]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 54 87 18 29 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 54 183 (by decide) (by decide)
    change ramseyMaxGap ((54 : ℕ) : ℝ) 21 (((87 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_18_29]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 54 86 27 43 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 54 184 (by decide) (by decide)
    change ramseyMaxGap ((54 : ℕ) : ℝ) 21 (((86 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_27_43]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 54 80 27 40 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 54 190 (by decide) (by decide)
    change ramseyMaxGap ((54 : ℕ) : ℝ) 21 (((80 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_27_40]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 54 65 54 65 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 54 205 (by decide) (by decide)
    change ramseyMaxGap ((54 : ℕ) : ℝ) 21 (((65 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_54_65]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 54 62 27 31 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 54 208 (by decide) (by decide)
    change ramseyMaxGap ((54 : ℕ) : ℝ) 21 (((62 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_27_31]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 54 10 27 5 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 54 260 (by decide) (by decide)
    change ramseyMaxGap ((54 : ℕ) : ℝ) 21 (((10 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_27_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 54 9 6 1 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 54 261 (by decide) (by decide)
    change ramseyMaxGap ((54 : ℕ) : ℝ) 21 (((9 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_6_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 54 7 54 7 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 54 263 (by decide) (by decide)
    change ramseyMaxGap ((54 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_54_7]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 54 6 9 1 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 54 264 (by decide) (by decide)
    change ramseyMaxGap ((54 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_9_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 54 5 54 5 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 54 265 (by decide) (by decide)
    change ramseyMaxGap ((54 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_54_5]
    norm_num [maximumGapScale]

theorem certified_period_54 :
    tablePeriodIntervals 54 accepted54 = rationalPeriodIntervals 54 :=
  exact_period_intervals 54 (by decide) accepted54 rejected54
    accepted_exact_54 admissible_54 checked_rejections_54 checked_keys_54
