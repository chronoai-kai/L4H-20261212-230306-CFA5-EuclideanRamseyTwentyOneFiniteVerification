import periods.Period34Data
import normalized.Sample34_3
import normalized.Sample17_2
import normalized.Sample34_5
import normalized.Sample17_3
import normalized.Sample34_13
import normalized.Sample34_39
import normalized.Sample17_20
import normalized.Sample34_41
import normalized.Sample34_55
import normalized.Sample17_41

private theorem accepted_exact_34 : ∀ entry ∈ accepted34, tableEntryExact 34 entry := by
  intro entry member
  simp only [accepted34, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 34 3 34 3 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_34_3]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 34 4 17 2 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_17_2]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 34 5 34 5 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_34_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 34 6 17 3 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_17_3]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 34 13 34 13 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_34_13]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 34 39 34 39 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_34_39]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 34 40 17 20 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_17_20]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 34 41 34 41 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_34_41]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 34 55 34 55 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_34_55]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 34 82 17 41 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_17_41]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 34 82 17 41 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 34 88 (by decide) (by decide)
    change ramseyMaxGap ((34 : ℕ) : ℝ) 21 (((82 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_17_41]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 34 55 34 55 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 34 115 (by decide) (by decide)
    change ramseyMaxGap ((34 : ℕ) : ℝ) 21 (((55 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_34_55]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 34 41 34 41 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 34 129 (by decide) (by decide)
    change ramseyMaxGap ((34 : ℕ) : ℝ) 21 (((41 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_34_41]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 34 40 17 20 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 34 130 (by decide) (by decide)
    change ramseyMaxGap ((34 : ℕ) : ℝ) 21 (((40 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_17_20]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 34 39 34 39 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 34 131 (by decide) (by decide)
    change ramseyMaxGap ((34 : ℕ) : ℝ) 21 (((39 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_34_39]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 34 13 34 13 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 34 157 (by decide) (by decide)
    change ramseyMaxGap ((34 : ℕ) : ℝ) 21 (((13 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_34_13]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 34 6 17 3 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 34 164 (by decide) (by decide)
    change ramseyMaxGap ((34 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_17_3]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 34 5 34 5 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 34 165 (by decide) (by decide)
    change ramseyMaxGap ((34 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_34_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 34 4 17 2 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 34 166 (by decide) (by decide)
    change ramseyMaxGap ((34 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_17_2]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 34 3 34 3 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 34 167 (by decide) (by decide)
    change ramseyMaxGap ((34 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_34_3]
    norm_num [maximumGapScale]

theorem certified_period_34 :
    tablePeriodIntervals 34 accepted34 = rationalPeriodIntervals 34 :=
  exact_period_intervals 34 (by decide) accepted34 rejected34
    accepted_exact_34 admissible_34 checked_rejections_34 checked_keys_34
