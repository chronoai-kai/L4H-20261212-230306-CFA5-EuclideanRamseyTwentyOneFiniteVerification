import periods.Period32Data
import normalized.Sample32_3
import normalized.Sample8_1
import normalized.Sample16_3

private theorem accepted_exact_32 : ∀ entry ∈ accepted32, tableEntryExact 32 entry := by
  intro entry member
  simp only [accepted32, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 32 3 32 3 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_32_3]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 32 4 8 1 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_8_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 32 6 16 3 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_16_3]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 32 6 16 3 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 32 154 (by decide) (by decide)
    change ramseyMaxGap ((32 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_16_3]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 32 4 8 1 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 32 156 (by decide) (by decide)
    change ramseyMaxGap ((32 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_8_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 32 3 32 3 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 32 157 (by decide) (by decide)
    change ramseyMaxGap ((32 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_32_3]
    norm_num [maximumGapScale]

theorem certified_period_32 :
    tablePeriodIntervals 32 accepted32 = rationalPeriodIntervals 32 :=
  exact_period_intervals 32 (by decide) accepted32 rejected32
    accepted_exact_32 admissible_32 checked_rejections_32 checked_keys_32
