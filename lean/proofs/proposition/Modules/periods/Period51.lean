import periods.Period51Data
import normalized.Sample51_4
import normalized.Sample51_5
import normalized.Sample17_2
import normalized.Sample51_7
import normalized.Sample17_3
import normalized.Sample17_20
import normalized.Sample51_82
import normalized.Sample17_41

private theorem accepted_exact_51 : ∀ entry ∈ accepted51, tableEntryExact 51 entry := by
  intro entry member
  simp only [accepted51, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 51 4 51 4 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_51_4]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 51 5 51 5 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_51_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 51 6 17 2 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_17_2]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 51 7 51 7 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_51_7]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 51 9 17 3 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_17_3]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 51 60 17 20 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_17_20]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 51 82 51 82 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_51_82]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 51 123 17 41 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_17_41]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 51 123 17 41 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 51 132 (by decide) (by decide)
    change ramseyMaxGap ((51 : ℕ) : ℝ) 21 (((123 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_17_41]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 51 82 51 82 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 51 173 (by decide) (by decide)
    change ramseyMaxGap ((51 : ℕ) : ℝ) 21 (((82 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_51_82]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 51 60 17 20 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 51 195 (by decide) (by decide)
    change ramseyMaxGap ((51 : ℕ) : ℝ) 21 (((60 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_17_20]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 51 9 17 3 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 51 246 (by decide) (by decide)
    change ramseyMaxGap ((51 : ℕ) : ℝ) 21 (((9 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_17_3]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 51 7 51 7 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 51 248 (by decide) (by decide)
    change ramseyMaxGap ((51 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_51_7]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 51 6 17 2 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 51 249 (by decide) (by decide)
    change ramseyMaxGap ((51 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_17_2]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 51 5 51 5 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 51 250 (by decide) (by decide)
    change ramseyMaxGap ((51 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_51_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 51 4 51 4 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 51 251 (by decide) (by decide)
    change ramseyMaxGap ((51 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_51_4]
    norm_num [maximumGapScale]

theorem certified_period_51 :
    tablePeriodIntervals 51 accepted51 = rationalPeriodIntervals 51 :=
  exact_period_intervals 51 (by decide) accepted51 rejected51
    accepted_exact_51 admissible_51 checked_rejections_51 checked_keys_51
