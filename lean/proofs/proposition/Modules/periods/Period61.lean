import periods.Period61Data
import normalized.Sample61_5
import normalized.Sample61_6
import normalized.Sample61_7
import normalized.Sample61_8
import normalized.Sample61_9
import normalized.Sample61_10
import normalized.Sample61_11
import normalized.Sample61_23
import normalized.Sample61_70
import normalized.Sample61_90
import normalized.Sample61_98
import normalized.Sample61_125
import normalized.Sample61_147

private theorem accepted_exact_61 : ∀ entry ∈ accepted61, tableEntryExact 61 entry := by
  intro entry member
  simp only [accepted61, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 61 5 61 5 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_61_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 61 6 61 6 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_61_6]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 61 7 61 7 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_61_7]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 61 8 61 8 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_61_8]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 61 9 61 9 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_61_9]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 61 10 61 10 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_61_10]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 61 11 61 11 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_61_11]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 61 23 61 23 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_61_23]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 61 70 61 70 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_61_70]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 61 90 61 90 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_61_90]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 61 98 61 98 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_61_98]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 61 125 61 125 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_61_125]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 61 147 61 147 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_61_147]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 61 147 61 147 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 61 158 (by decide) (by decide)
    change ramseyMaxGap ((61 : ℕ) : ℝ) 21 (((147 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_61_147]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 61 125 61 125 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 61 180 (by decide) (by decide)
    change ramseyMaxGap ((61 : ℕ) : ℝ) 21 (((125 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_61_125]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 61 98 61 98 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 61 207 (by decide) (by decide)
    change ramseyMaxGap ((61 : ℕ) : ℝ) 21 (((98 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_61_98]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 61 90 61 90 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 61 215 (by decide) (by decide)
    change ramseyMaxGap ((61 : ℕ) : ℝ) 21 (((90 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_61_90]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 61 70 61 70 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 61 235 (by decide) (by decide)
    change ramseyMaxGap ((61 : ℕ) : ℝ) 21 (((70 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_61_70]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 61 23 61 23 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 61 282 (by decide) (by decide)
    change ramseyMaxGap ((61 : ℕ) : ℝ) 21 (((23 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_61_23]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 61 11 61 11 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 61 294 (by decide) (by decide)
    change ramseyMaxGap ((61 : ℕ) : ℝ) 21 (((11 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_61_11]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 61 10 61 10 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 61 295 (by decide) (by decide)
    change ramseyMaxGap ((61 : ℕ) : ℝ) 21 (((10 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_61_10]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 61 9 61 9 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 61 296 (by decide) (by decide)
    change ramseyMaxGap ((61 : ℕ) : ℝ) 21 (((9 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_61_9]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 61 8 61 8 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 61 297 (by decide) (by decide)
    change ramseyMaxGap ((61 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_61_8]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 61 7 61 7 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 61 298 (by decide) (by decide)
    change ramseyMaxGap ((61 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_61_7]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 61 6 61 6 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 61 299 (by decide) (by decide)
    change ramseyMaxGap ((61 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_61_6]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 61 5 61 5 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 61 300 (by decide) (by decide)
    change ramseyMaxGap ((61 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_61_5]
    norm_num [maximumGapScale]

theorem certified_period_61 :
    tablePeriodIntervals 61 accepted61 = rationalPeriodIntervals 61 :=
  exact_period_intervals 61 (by decide) accepted61 rejected61
    accepted_exact_61 admissible_61 checked_rejections_61 checked_keys_61
