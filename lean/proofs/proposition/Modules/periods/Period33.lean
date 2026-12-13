import periods.Period33Data
import normalized.Sample11_1
import normalized.Sample33_4
import normalized.Sample11_2
import normalized.Sample33_38
import normalized.Sample33_49
import normalized.Sample33_53

private theorem accepted_exact_33 : ∀ entry ∈ accepted33, tableEntryExact 33 entry := by
  intro entry member
  simp only [accepted33, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 33 3 11 1 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_11_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 33 4 33 4 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_33_4]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 33 6 11 2 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_11_2]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 33 38 33 38 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_33_38]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 33 49 33 49 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_33_49]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 33 53 33 53 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_33_53]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 33 53 33 53 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 33 112 (by decide) (by decide)
    change ramseyMaxGap ((33 : ℕ) : ℝ) 21 (((53 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_33_53]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 33 49 33 49 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 33 116 (by decide) (by decide)
    change ramseyMaxGap ((33 : ℕ) : ℝ) 21 (((49 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_33_49]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 33 38 33 38 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 33 127 (by decide) (by decide)
    change ramseyMaxGap ((33 : ℕ) : ℝ) 21 (((38 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_33_38]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 33 6 11 2 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 33 159 (by decide) (by decide)
    change ramseyMaxGap ((33 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_11_2]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 33 4 33 4 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 33 161 (by decide) (by decide)
    change ramseyMaxGap ((33 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_33_4]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 33 3 11 1 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 33 162 (by decide) (by decide)
    change ramseyMaxGap ((33 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_11_1]
    norm_num [maximumGapScale]

theorem certified_period_33 :
    tablePeriodIntervals 33 accepted33 = rationalPeriodIntervals 33 :=
  exact_period_intervals 33 (by decide) accepted33 rejected33
    accepted_exact_33 admissible_33 checked_rejections_33 checked_keys_33
