import periods.Period43Data
import normalized.Sample43_4
import normalized.Sample43_5
import normalized.Sample43_6
import normalized.Sample43_7
import normalized.Sample43_8
import normalized.Sample43_69

private theorem accepted_exact_43 : ∀ entry ∈ accepted43, tableEntryExact 43 entry := by
  intro entry member
  simp only [accepted43, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 43 4 43 4 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_43_4]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 43 5 43 5 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_43_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 43 6 43 6 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_43_6]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 43 7 43 7 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_43_7]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 43 8 43 8 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_43_8]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 43 69 43 69 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_43_69]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 43 69 43 69 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 43 146 (by decide) (by decide)
    change ramseyMaxGap ((43 : ℕ) : ℝ) 21 (((69 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_43_69]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 43 8 43 8 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 43 207 (by decide) (by decide)
    change ramseyMaxGap ((43 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_43_8]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 43 7 43 7 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 43 208 (by decide) (by decide)
    change ramseyMaxGap ((43 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_43_7]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 43 6 43 6 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 43 209 (by decide) (by decide)
    change ramseyMaxGap ((43 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_43_6]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 43 5 43 5 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 43 210 (by decide) (by decide)
    change ramseyMaxGap ((43 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_43_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 43 4 43 4 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 43 211 (by decide) (by decide)
    change ramseyMaxGap ((43 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_43_4]
    norm_num [maximumGapScale]

theorem certified_period_43 :
    tablePeriodIntervals 43 accepted43 = rationalPeriodIntervals 43 :=
  exact_period_intervals 43 (by decide) accepted43 rejected43
    accepted_exact_43 admissible_43 checked_rejections_43 checked_keys_43
