import periods.Period57Data
import normalized.Sample57_5
import normalized.Sample19_2
import normalized.Sample57_7
import normalized.Sample57_8
import normalized.Sample19_3
import normalized.Sample57_10
import normalized.Sample57_11
import normalized.Sample57_22
import normalized.Sample57_65
import normalized.Sample57_67
import normalized.Sample19_28
import normalized.Sample57_91
import normalized.Sample57_92
import normalized.Sample19_39

private theorem accepted_exact_57 : ∀ entry ∈ accepted57, tableEntryExact 57 entry := by
  intro entry member
  simp only [accepted57, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 57 5 57 5 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_57_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 57 6 19 2 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_19_2]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 57 7 57 7 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_57_7]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 57 8 57 8 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_57_8]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 57 9 19 3 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_19_3]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 57 10 57 10 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_57_10]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 57 11 57 11 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_57_11]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 57 22 57 22 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_57_22]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 57 65 57 65 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_57_65]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 57 67 57 67 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_57_67]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 57 84 19 28 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_19_28]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 57 91 57 91 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_57_91]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 57 92 57 92 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_57_92]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 57 117 19 39 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_19_39]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 57 117 19 39 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 57 168 (by decide) (by decide)
    change ramseyMaxGap ((57 : ℕ) : ℝ) 21 (((117 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_19_39]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 57 92 57 92 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 57 193 (by decide) (by decide)
    change ramseyMaxGap ((57 : ℕ) : ℝ) 21 (((92 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_57_92]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 57 91 57 91 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 57 194 (by decide) (by decide)
    change ramseyMaxGap ((57 : ℕ) : ℝ) 21 (((91 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_57_91]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 57 84 19 28 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 57 201 (by decide) (by decide)
    change ramseyMaxGap ((57 : ℕ) : ℝ) 21 (((84 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_19_28]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 57 67 57 67 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 57 218 (by decide) (by decide)
    change ramseyMaxGap ((57 : ℕ) : ℝ) 21 (((67 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_57_67]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 57 65 57 65 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 57 220 (by decide) (by decide)
    change ramseyMaxGap ((57 : ℕ) : ℝ) 21 (((65 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_57_65]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 57 22 57 22 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 57 263 (by decide) (by decide)
    change ramseyMaxGap ((57 : ℕ) : ℝ) 21 (((22 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_57_22]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 57 11 57 11 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 57 274 (by decide) (by decide)
    change ramseyMaxGap ((57 : ℕ) : ℝ) 21 (((11 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_57_11]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 57 10 57 10 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 57 275 (by decide) (by decide)
    change ramseyMaxGap ((57 : ℕ) : ℝ) 21 (((10 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_57_10]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 57 9 19 3 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 57 276 (by decide) (by decide)
    change ramseyMaxGap ((57 : ℕ) : ℝ) 21 (((9 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_19_3]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 57 8 57 8 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 57 277 (by decide) (by decide)
    change ramseyMaxGap ((57 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_57_8]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 57 7 57 7 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 57 278 (by decide) (by decide)
    change ramseyMaxGap ((57 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_57_7]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 57 6 19 2 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 57 279 (by decide) (by decide)
    change ramseyMaxGap ((57 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_19_2]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 57 5 57 5 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 57 280 (by decide) (by decide)
    change ramseyMaxGap ((57 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_57_5]
    norm_num [maximumGapScale]

theorem certified_period_57 :
    tablePeriodIntervals 57 accepted57 = rationalPeriodIntervals 57 :=
  exact_period_intervals 57 (by decide) accepted57 rejected57
    accepted_exact_57 admissible_57 checked_rejections_57 checked_keys_57
