import periods.Period35Data
import normalized.Sample35_3
import normalized.Sample35_4
import normalized.Sample7_1
import normalized.Sample35_6
import normalized.Sample7_8

private theorem accepted_exact_35 : ∀ entry ∈ accepted35, tableEntryExact 35 entry := by
  intro entry member
  simp only [accepted35, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 35 3 35 3 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_35_3]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 35 4 35 4 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_35_4]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 35 5 7 1 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_7_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 35 6 35 6 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_35_6]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 35 40 7 8 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_7_8]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 35 40 7 8 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 35 135 (by decide) (by decide)
    change ramseyMaxGap ((35 : ℕ) : ℝ) 21 (((40 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_7_8]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 35 6 35 6 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 35 169 (by decide) (by decide)
    change ramseyMaxGap ((35 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_35_6]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 35 5 7 1 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 35 170 (by decide) (by decide)
    change ramseyMaxGap ((35 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_7_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 35 4 35 4 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 35 171 (by decide) (by decide)
    change ramseyMaxGap ((35 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_35_4]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 35 3 35 3 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 35 172 (by decide) (by decide)
    change ramseyMaxGap ((35 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_35_3]
    norm_num [maximumGapScale]

theorem certified_period_35 :
    tablePeriodIntervals 35 accepted35 = rationalPeriodIntervals 35 :=
  exact_period_intervals 35 (by decide) accepted35 rejected35
    accepted_exact_35 admissible_35 checked_rejections_35 checked_keys_35
