import periods.Period37Data
import normalized.Sample37_3
import normalized.Sample37_4
import normalized.Sample37_5
import normalized.Sample37_6
import normalized.Sample37_7
import normalized.Sample37_14
import normalized.Sample37_55
import normalized.Sample37_59
import normalized.Sample37_76
import normalized.Sample37_90

private theorem accepted_exact_37 : ∀ entry ∈ accepted37, tableEntryExact 37 entry := by
  intro entry member
  simp only [accepted37, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 37 3 37 3 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_37_3]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 37 4 37 4 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_37_4]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 37 5 37 5 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_37_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 37 6 37 6 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_37_6]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 37 7 37 7 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_37_7]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 37 14 37 14 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_37_14]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 37 55 37 55 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_37_55]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 37 59 37 59 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_37_59]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 37 76 37 76 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_37_76]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 37 90 37 90 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_37_90]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 37 90 37 90 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 37 95 (by decide) (by decide)
    change ramseyMaxGap ((37 : ℕ) : ℝ) 21 (((90 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_37_90]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 37 76 37 76 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 37 109 (by decide) (by decide)
    change ramseyMaxGap ((37 : ℕ) : ℝ) 21 (((76 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_37_76]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 37 59 37 59 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 37 126 (by decide) (by decide)
    change ramseyMaxGap ((37 : ℕ) : ℝ) 21 (((59 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_37_59]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 37 55 37 55 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 37 130 (by decide) (by decide)
    change ramseyMaxGap ((37 : ℕ) : ℝ) 21 (((55 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_37_55]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 37 14 37 14 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 37 171 (by decide) (by decide)
    change ramseyMaxGap ((37 : ℕ) : ℝ) 21 (((14 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_37_14]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 37 7 37 7 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 37 178 (by decide) (by decide)
    change ramseyMaxGap ((37 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_37_7]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 37 6 37 6 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 37 179 (by decide) (by decide)
    change ramseyMaxGap ((37 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_37_6]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 37 5 37 5 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 37 180 (by decide) (by decide)
    change ramseyMaxGap ((37 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_37_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 37 4 37 4 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 37 181 (by decide) (by decide)
    change ramseyMaxGap ((37 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_37_4]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 37 3 37 3 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 37 182 (by decide) (by decide)
    change ramseyMaxGap ((37 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_37_3]
    norm_num [maximumGapScale]

theorem certified_period_37 :
    tablePeriodIntervals 37 accepted37 = rationalPeriodIntervals 37 :=
  exact_period_intervals 37 (by decide) accepted37 rejected37
    accepted_exact_37 admissible_37 checked_rejections_37 checked_keys_37
