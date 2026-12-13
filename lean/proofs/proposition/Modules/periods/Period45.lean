import periods.Period45Data
import normalized.Sample45_4
import normalized.Sample9_1
import normalized.Sample15_2
import normalized.Sample45_8
import normalized.Sample45_17
import normalized.Sample45_52
import normalized.Sample45_53
import normalized.Sample5_6
import normalized.Sample5_8

private theorem accepted_exact_45 : ∀ entry ∈ accepted45, tableEntryExact 45 entry := by
  intro entry member
  simp only [accepted45, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 45 4 45 4 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_45_4]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 45 5 9 1 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_9_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 45 6 15 2 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_15_2]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 45 8 45 8 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_45_8]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 45 17 45 17 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_45_17]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 45 52 45 52 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_45_52]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 45 53 45 53 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_45_53]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 45 54 5 6 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_5_6]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 45 72 5 8 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_5_8]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 45 72 5 8 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 45 153 (by decide) (by decide)
    change ramseyMaxGap ((45 : ℕ) : ℝ) 21 (((72 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_5_8]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 45 54 5 6 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 45 171 (by decide) (by decide)
    change ramseyMaxGap ((45 : ℕ) : ℝ) 21 (((54 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_5_6]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 45 53 45 53 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 45 172 (by decide) (by decide)
    change ramseyMaxGap ((45 : ℕ) : ℝ) 21 (((53 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_45_53]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 45 52 45 52 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 45 173 (by decide) (by decide)
    change ramseyMaxGap ((45 : ℕ) : ℝ) 21 (((52 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_45_52]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 45 17 45 17 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 45 208 (by decide) (by decide)
    change ramseyMaxGap ((45 : ℕ) : ℝ) 21 (((17 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_45_17]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 45 8 45 8 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 45 217 (by decide) (by decide)
    change ramseyMaxGap ((45 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_45_8]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 45 6 15 2 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 45 219 (by decide) (by decide)
    change ramseyMaxGap ((45 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_15_2]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 45 5 9 1 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 45 220 (by decide) (by decide)
    change ramseyMaxGap ((45 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_9_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 45 4 45 4 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 45 221 (by decide) (by decide)
    change ramseyMaxGap ((45 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_45_4]
    norm_num [maximumGapScale]

theorem certified_period_45 :
    tablePeriodIntervals 45 accepted45 = rationalPeriodIntervals 45 :=
  exact_period_intervals 45 (by decide) accepted45 rejected45
    accepted_exact_45 admissible_45 checked_rejections_45 checked_keys_45
