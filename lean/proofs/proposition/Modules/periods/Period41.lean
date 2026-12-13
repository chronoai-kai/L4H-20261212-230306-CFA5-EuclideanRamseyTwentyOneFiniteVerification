import periods.Period41Data
import normalized.Sample41_4
import normalized.Sample41_5
import normalized.Sample41_6
import normalized.Sample41_7
import normalized.Sample41_47
import normalized.Sample41_66
import normalized.Sample41_99

private theorem accepted_exact_41 : ∀ entry ∈ accepted41, tableEntryExact 41 entry := by
  intro entry member
  simp only [accepted41, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 41 4 41 4 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_41_4]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 41 5 41 5 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_41_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 41 6 41 6 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_41_6]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 41 7 41 7 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_41_7]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 41 47 41 47 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_41_47]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 41 66 41 66 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_41_66]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 41 99 41 99 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_41_99]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 41 99 41 99 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 41 106 (by decide) (by decide)
    change ramseyMaxGap ((41 : ℕ) : ℝ) 21 (((99 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_41_99]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 41 66 41 66 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 41 139 (by decide) (by decide)
    change ramseyMaxGap ((41 : ℕ) : ℝ) 21 (((66 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_41_66]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 41 47 41 47 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 41 158 (by decide) (by decide)
    change ramseyMaxGap ((41 : ℕ) : ℝ) 21 (((47 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_41_47]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 41 7 41 7 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 41 198 (by decide) (by decide)
    change ramseyMaxGap ((41 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_41_7]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 41 6 41 6 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 41 199 (by decide) (by decide)
    change ramseyMaxGap ((41 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_41_6]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 41 5 41 5 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 41 200 (by decide) (by decide)
    change ramseyMaxGap ((41 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_41_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 41 4 41 4 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 41 201 (by decide) (by decide)
    change ramseyMaxGap ((41 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_41_4]
    norm_num [maximumGapScale]

theorem certified_period_41 :
    tablePeriodIntervals 41 accepted41 = rationalPeriodIntervals 41 :=
  exact_period_intervals 41 (by decide) accepted41 rejected41
    accepted_exact_41 admissible_41 checked_rejections_41 checked_keys_41
