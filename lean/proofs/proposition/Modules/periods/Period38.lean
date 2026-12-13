import periods.Period38Data
import normalized.Sample38_3
import normalized.Sample19_2
import normalized.Sample38_5
import normalized.Sample38_7
import normalized.Sample19_28
import normalized.Sample38_61
import normalized.Sample19_39

private theorem accepted_exact_38 : ∀ entry ∈ accepted38, tableEntryExact 38 entry := by
  intro entry member
  simp only [accepted38, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 38 3 38 3 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_38_3]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 38 4 19 2 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_19_2]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 38 5 38 5 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_38_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 38 7 38 7 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_38_7]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 38 56 19 28 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_19_28]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 38 61 38 61 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_38_61]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 38 78 19 39 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_19_39]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 38 78 19 39 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 38 112 (by decide) (by decide)
    change ramseyMaxGap ((38 : ℕ) : ℝ) 21 (((78 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_19_39]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 38 61 38 61 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 38 129 (by decide) (by decide)
    change ramseyMaxGap ((38 : ℕ) : ℝ) 21 (((61 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_38_61]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 38 56 19 28 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 38 134 (by decide) (by decide)
    change ramseyMaxGap ((38 : ℕ) : ℝ) 21 (((56 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_19_28]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 38 7 38 7 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 38 183 (by decide) (by decide)
    change ramseyMaxGap ((38 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_38_7]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 38 5 38 5 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 38 185 (by decide) (by decide)
    change ramseyMaxGap ((38 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_38_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 38 4 19 2 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 38 186 (by decide) (by decide)
    change ramseyMaxGap ((38 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_19_2]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 38 3 38 3 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 38 187 (by decide) (by decide)
    change ramseyMaxGap ((38 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_38_3]
    norm_num [maximumGapScale]

theorem certified_period_38 :
    tablePeriodIntervals 38 accepted38 = rationalPeriodIntervals 38 :=
  exact_period_intervals 38 (by decide) accepted38 rejected38
    accepted_exact_38 admissible_38 checked_rejections_38 checked_keys_38
