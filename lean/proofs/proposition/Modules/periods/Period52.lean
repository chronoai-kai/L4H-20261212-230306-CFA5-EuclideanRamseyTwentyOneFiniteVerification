import periods.Period52Data
import normalized.Sample13_1
import normalized.Sample52_5
import normalized.Sample26_3
import normalized.Sample52_7
import normalized.Sample52_9
import normalized.Sample13_5
import normalized.Sample52_77
import normalized.Sample52_83
import normalized.Sample13_21

private theorem accepted_exact_52 : ∀ entry ∈ accepted52, tableEntryExact 52 entry := by
  intro entry member
  simp only [accepted52, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 52 4 13 1 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_13_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 52 5 52 5 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_52_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 52 6 26 3 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_26_3]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 52 7 52 7 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_52_7]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 52 9 52 9 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_52_9]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 52 20 13 5 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_13_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 52 77 52 77 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_52_77]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 52 83 52 83 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_52_83]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 52 84 13 21 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_13_21]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 52 84 13 21 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 52 176 (by decide) (by decide)
    change ramseyMaxGap ((52 : ℕ) : ℝ) 21 (((84 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_13_21]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 52 83 52 83 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 52 177 (by decide) (by decide)
    change ramseyMaxGap ((52 : ℕ) : ℝ) 21 (((83 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_52_83]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 52 77 52 77 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 52 183 (by decide) (by decide)
    change ramseyMaxGap ((52 : ℕ) : ℝ) 21 (((77 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_52_77]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 52 20 13 5 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 52 240 (by decide) (by decide)
    change ramseyMaxGap ((52 : ℕ) : ℝ) 21 (((20 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_13_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 52 9 52 9 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 52 251 (by decide) (by decide)
    change ramseyMaxGap ((52 : ℕ) : ℝ) 21 (((9 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_52_9]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 52 7 52 7 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 52 253 (by decide) (by decide)
    change ramseyMaxGap ((52 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_52_7]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 52 6 26 3 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 52 254 (by decide) (by decide)
    change ramseyMaxGap ((52 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_26_3]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 52 5 52 5 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 52 255 (by decide) (by decide)
    change ramseyMaxGap ((52 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_52_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 52 4 13 1 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 52 256 (by decide) (by decide)
    change ramseyMaxGap ((52 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_13_1]
    norm_num [maximumGapScale]

theorem certified_period_52 :
    tablePeriodIntervals 52 accepted52 = rationalPeriodIntervals 52 :=
  exact_period_intervals 52 (by decide) accepted52 rejected52
    accepted_exact_52 admissible_52 checked_rejections_52 checked_keys_52
