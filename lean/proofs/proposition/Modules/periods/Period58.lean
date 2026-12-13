import periods.Period58Data
import normalized.Sample58_5
import normalized.Sample29_3
import normalized.Sample58_7
import normalized.Sample29_4
import normalized.Sample29_5
import normalized.Sample58_11
import normalized.Sample29_11
import normalized.Sample29_35
import normalized.Sample29_43
import normalized.Sample58_93
import normalized.Sample58_119
import normalized.Sample29_70

private theorem accepted_exact_58 : ∀ entry ∈ accepted58, tableEntryExact 58 entry := by
  intro entry member
  simp only [accepted58, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 58 5 58 5 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_58_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 58 6 29 3 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_29_3]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 58 7 58 7 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_58_7]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 58 8 29 4 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_29_4]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 58 10 29 5 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_29_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 58 11 58 11 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_58_11]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 58 22 29 11 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_29_11]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 58 70 29 35 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_29_35]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 58 86 29 43 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_29_43]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 58 93 58 93 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_58_93]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 58 119 58 119 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_58_119]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 58 140 29 70 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_29_70]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 58 140 29 70 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 58 150 (by decide) (by decide)
    change ramseyMaxGap ((58 : ℕ) : ℝ) 21 (((140 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_29_70]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 58 119 58 119 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 58 171 (by decide) (by decide)
    change ramseyMaxGap ((58 : ℕ) : ℝ) 21 (((119 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_58_119]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 58 93 58 93 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 58 197 (by decide) (by decide)
    change ramseyMaxGap ((58 : ℕ) : ℝ) 21 (((93 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_58_93]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 58 86 29 43 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 58 204 (by decide) (by decide)
    change ramseyMaxGap ((58 : ℕ) : ℝ) 21 (((86 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_29_43]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 58 70 29 35 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 58 220 (by decide) (by decide)
    change ramseyMaxGap ((58 : ℕ) : ℝ) 21 (((70 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_29_35]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 58 22 29 11 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 58 268 (by decide) (by decide)
    change ramseyMaxGap ((58 : ℕ) : ℝ) 21 (((22 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_29_11]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 58 11 58 11 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 58 279 (by decide) (by decide)
    change ramseyMaxGap ((58 : ℕ) : ℝ) 21 (((11 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_58_11]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 58 10 29 5 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 58 280 (by decide) (by decide)
    change ramseyMaxGap ((58 : ℕ) : ℝ) 21 (((10 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_29_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 58 8 29 4 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 58 282 (by decide) (by decide)
    change ramseyMaxGap ((58 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_29_4]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 58 7 58 7 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 58 283 (by decide) (by decide)
    change ramseyMaxGap ((58 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_58_7]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 58 6 29 3 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 58 284 (by decide) (by decide)
    change ramseyMaxGap ((58 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_29_3]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 58 5 58 5 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 58 285 (by decide) (by decide)
    change ramseyMaxGap ((58 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_58_5]
    norm_num [maximumGapScale]

theorem certified_period_58 :
    tablePeriodIntervals 58 accepted58 = rationalPeriodIntervals 58 :=
  exact_period_intervals 58 (by decide) accepted58 rejected58
    accepted_exact_58 admissible_58 checked_rejections_58 checked_keys_58
