import periods.Period40Data
import normalized.Sample8_1
import normalized.Sample40_7
import normalized.Sample40_59

private theorem accepted_exact_40 : ∀ entry ∈ accepted40, tableEntryExact 40 entry := by
  intro entry member
  simp only [accepted40, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 40 5 8 1 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_8_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 40 7 40 7 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_40_7]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 40 59 40 59 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_40_59]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 40 59 40 59 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 40 141 (by decide) (by decide)
    change ramseyMaxGap ((40 : ℕ) : ℝ) 21 (((59 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_40_59]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 40 7 40 7 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 40 193 (by decide) (by decide)
    change ramseyMaxGap ((40 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_40_7]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 40 5 8 1 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 40 195 (by decide) (by decide)
    change ramseyMaxGap ((40 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_8_1]
    norm_num [maximumGapScale]

theorem certified_period_40 :
    tablePeriodIntervals 40 accepted40 = rationalPeriodIntervals 40 :=
  exact_period_intervals 40 (by decide) accepted40 rejected40
    accepted_exact_40 admissible_40 checked_rejections_40 checked_keys_40
