import periods.Period44Data
import normalized.Sample11_1
import normalized.Sample44_5
import normalized.Sample22_3
import normalized.Sample44_53
import normalized.Sample44_65
import normalized.Sample44_71

private theorem accepted_exact_44 : ∀ entry ∈ accepted44, tableEntryExact 44 entry := by
  intro entry member
  simp only [accepted44, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 44 4 11 1 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_11_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 44 5 44 5 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_44_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 44 6 22 3 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_22_3]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 44 53 44 53 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_44_53]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 44 65 44 65 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_44_65]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 44 71 44 71 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_44_71]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 44 71 44 71 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 44 149 (by decide) (by decide)
    change ramseyMaxGap ((44 : ℕ) : ℝ) 21 (((71 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_44_71]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 44 65 44 65 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 44 155 (by decide) (by decide)
    change ramseyMaxGap ((44 : ℕ) : ℝ) 21 (((65 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_44_65]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 44 53 44 53 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 44 167 (by decide) (by decide)
    change ramseyMaxGap ((44 : ℕ) : ℝ) 21 (((53 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_44_53]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 44 6 22 3 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 44 214 (by decide) (by decide)
    change ramseyMaxGap ((44 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_22_3]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 44 5 44 5 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 44 215 (by decide) (by decide)
    change ramseyMaxGap ((44 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_44_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 44 4 11 1 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 44 216 (by decide) (by decide)
    change ramseyMaxGap ((44 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_11_1]
    norm_num [maximumGapScale]

theorem certified_period_44 :
    tablePeriodIntervals 44 accepted44 = rationalPeriodIntervals 44 :=
  exact_period_intervals 44 (by decide) accepted44 rejected44
    accepted_exact_44 admissible_44 checked_rejections_44 checked_keys_44
