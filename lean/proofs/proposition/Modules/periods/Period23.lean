import periods.Period23Data
import normalized.Sample23_2
import normalized.Sample23_3
import normalized.Sample23_4
import normalized.Sample23_34

private theorem accepted_exact_23 : ∀ entry ∈ accepted23, tableEntryExact 23 entry := by
  intro entry member
  simp only [accepted23, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 23 2 23 2 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_23_2]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 23 3 23 3 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_23_3]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 23 4 23 4 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_23_4]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 23 34 23 34 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_23_34]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 23 34 23 34 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 23 81 (by decide) (by decide)
    change ramseyMaxGap ((23 : ℕ) : ℝ) 21 (((34 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_23_34]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 23 4 23 4 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 23 111 (by decide) (by decide)
    change ramseyMaxGap ((23 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_23_4]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 23 3 23 3 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 23 112 (by decide) (by decide)
    change ramseyMaxGap ((23 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_23_3]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 23 2 23 2 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 23 113 (by decide) (by decide)
    change ramseyMaxGap ((23 : ℕ) : ℝ) 21 (((2 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_23_2]
    norm_num [maximumGapScale]

theorem certified_period_23 :
    tablePeriodIntervals 23 accepted23 = rationalPeriodIntervals 23 :=
  exact_period_intervals 23 (by decide) accepted23 rejected23
    accepted_exact_23 admissible_23 checked_rejections_23 checked_keys_23
