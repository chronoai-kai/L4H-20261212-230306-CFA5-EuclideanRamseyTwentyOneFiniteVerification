import periods.Period14Data
import normalized.Sample7_1

private theorem accepted_exact_14 : ∀ entry ∈ accepted14, tableEntryExact 14 entry := by
  intro entry member
  simp only [accepted14, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 14 2 7 1 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_7_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 14 2 7 1 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 14 68 (by decide) (by decide)
    change ramseyMaxGap ((14 : ℕ) : ℝ) 21 (((2 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_7_1]
    norm_num [maximumGapScale]

theorem certified_period_14 :
    tablePeriodIntervals 14 accepted14 = rationalPeriodIntervals 14 :=
  exact_period_intervals 14 (by decide) accepted14 rejected14
    accepted_exact_14 admissible_14 checked_rejections_14 checked_keys_14
