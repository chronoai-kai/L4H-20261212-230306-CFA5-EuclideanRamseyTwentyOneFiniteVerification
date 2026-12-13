import periods.Period27Data
import normalized.Sample9_1
import normalized.Sample27_5
import normalized.Sample27_40

private theorem accepted_exact_27 : ∀ entry ∈ accepted27, tableEntryExact 27 entry := by
  intro entry member
  simp only [accepted27, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 27 3 9 1 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_9_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 27 5 27 5 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_27_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 27 40 27 40 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_27_40]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 27 40 27 40 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 27 95 (by decide) (by decide)
    change ramseyMaxGap ((27 : ℕ) : ℝ) 21 (((40 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_27_40]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 27 5 27 5 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 27 130 (by decide) (by decide)
    change ramseyMaxGap ((27 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_27_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 27 3 9 1 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 27 132 (by decide) (by decide)
    change ramseyMaxGap ((27 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_9_1]
    norm_num [maximumGapScale]

theorem certified_period_27 :
    tablePeriodIntervals 27 accepted27 = rationalPeriodIntervals 27 :=
  exact_period_intervals 27 (by decide) accepted27 rejected27
    accepted_exact_27 admissible_27 checked_rejections_27 checked_keys_27
