import periods.Period39Data
import normalized.Sample13_1
import normalized.Sample39_5
import normalized.Sample39_7
import normalized.Sample13_5
import normalized.Sample39_47
import normalized.Sample13_21
import normalized.Sample39_80
import normalized.Sample39_95

private theorem accepted_exact_39 : ∀ entry ∈ accepted39, tableEntryExact 39 entry := by
  intro entry member
  simp only [accepted39, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 39 3 13 1 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_13_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 39 5 39 5 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_39_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 39 7 39 7 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_39_7]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 39 15 13 5 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_13_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 39 47 39 47 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_39_47]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 39 63 13 21 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_13_21]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 39 80 39 80 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_39_80]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 39 95 39 95 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_39_95]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 39 95 39 95 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 39 100 (by decide) (by decide)
    change ramseyMaxGap ((39 : ℕ) : ℝ) 21 (((95 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_39_95]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 39 80 39 80 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 39 115 (by decide) (by decide)
    change ramseyMaxGap ((39 : ℕ) : ℝ) 21 (((80 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_39_80]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 39 63 13 21 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 39 132 (by decide) (by decide)
    change ramseyMaxGap ((39 : ℕ) : ℝ) 21 (((63 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_13_21]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 39 47 39 47 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 39 148 (by decide) (by decide)
    change ramseyMaxGap ((39 : ℕ) : ℝ) 21 (((47 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_39_47]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 39 15 13 5 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 39 180 (by decide) (by decide)
    change ramseyMaxGap ((39 : ℕ) : ℝ) 21 (((15 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_13_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 39 7 39 7 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 39 188 (by decide) (by decide)
    change ramseyMaxGap ((39 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_39_7]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 39 5 39 5 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 39 190 (by decide) (by decide)
    change ramseyMaxGap ((39 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_39_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 39 3 13 1 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 39 192 (by decide) (by decide)
    change ramseyMaxGap ((39 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_13_1]
    norm_num [maximumGapScale]

theorem certified_period_39 :
    tablePeriodIntervals 39 accepted39 = rationalPeriodIntervals 39 :=
  exact_period_intervals 39 (by decide) accepted39 rejected39
    accepted_exact_39 admissible_39 checked_rejections_39 checked_keys_39
