import periods.Period17Data
import normalized.Sample17_2
import normalized.Sample17_3
import normalized.Sample17_20
import normalized.Sample17_41

private theorem accepted_exact_17 : ∀ entry ∈ accepted17, tableEntryExact 17 entry := by
  intro entry member
  simp only [accepted17, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 17 2 17 2 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_17_2]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 17 3 17 3 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_17_3]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 17 20 17 20 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_17_20]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 17 41 17 41 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_17_41]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 17 41 17 41 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 17 44 (by decide) (by decide)
    change ramseyMaxGap ((17 : ℕ) : ℝ) 21 (((41 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_17_41]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 17 20 17 20 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 17 65 (by decide) (by decide)
    change ramseyMaxGap ((17 : ℕ) : ℝ) 21 (((20 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_17_20]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 17 3 17 3 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 17 82 (by decide) (by decide)
    change ramseyMaxGap ((17 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_17_3]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 17 2 17 2 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 17 83 (by decide) (by decide)
    change ramseyMaxGap ((17 : ℕ) : ℝ) 21 (((2 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_17_2]
    norm_num [maximumGapScale]

theorem certified_period_17 :
    tablePeriodIntervals 17 accepted17 = rationalPeriodIntervals 17 :=
  exact_period_intervals 17 (by decide) accepted17 rejected17
    accepted_exact_17 admissible_17 checked_rejections_17 checked_keys_17
