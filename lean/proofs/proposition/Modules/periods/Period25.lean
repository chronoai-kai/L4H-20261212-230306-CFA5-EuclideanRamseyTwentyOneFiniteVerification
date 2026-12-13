import periods.Period25Data
import normalized.Sample25_2
import normalized.Sample25_3
import normalized.Sample25_4
import normalized.Sample25_37
import normalized.Sample5_8

private theorem accepted_exact_25 : ∀ entry ∈ accepted25, tableEntryExact 25 entry := by
  intro entry member
  simp only [accepted25, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 25 2 25 2 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_25_2]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 25 3 25 3 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_25_3]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 25 4 25 4 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_25_4]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 25 37 25 37 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_25_37]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 25 40 5 8 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_5_8]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 25 40 5 8 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 25 85 (by decide) (by decide)
    change ramseyMaxGap ((25 : ℕ) : ℝ) 21 (((40 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_5_8]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 25 37 25 37 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 25 88 (by decide) (by decide)
    change ramseyMaxGap ((25 : ℕ) : ℝ) 21 (((37 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_25_37]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 25 4 25 4 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 25 121 (by decide) (by decide)
    change ramseyMaxGap ((25 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_25_4]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 25 3 25 3 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 25 122 (by decide) (by decide)
    change ramseyMaxGap ((25 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_25_3]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 25 2 25 2 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 25 123 (by decide) (by decide)
    change ramseyMaxGap ((25 : ℕ) : ℝ) 21 (((2 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_25_2]
    norm_num [maximumGapScale]

theorem certified_period_25 :
    tablePeriodIntervals 25 accepted25 = rationalPeriodIntervals 25 :=
  exact_period_intervals 25 (by decide) accepted25 rejected25
    accepted_exact_25 admissible_25 checked_rejections_25 checked_keys_25
