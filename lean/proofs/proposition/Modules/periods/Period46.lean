import periods.Period46Data
import normalized.Sample23_2
import normalized.Sample46_5
import normalized.Sample23_3
import normalized.Sample23_4
import normalized.Sample23_34
import normalized.Sample23_37
import normalized.Sample46_111
import normalized.Sample23_56

private theorem accepted_exact_46 : ∀ entry ∈ accepted46, tableEntryExact 46 entry := by
  intro entry member
  simp only [accepted46, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 46 4 23 2 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_23_2]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 46 5 46 5 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_46_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 46 6 23 3 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_23_3]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 46 8 23 4 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_23_4]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 46 68 23 34 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_23_34]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 46 74 23 37 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_23_37]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 46 111 46 111 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_46_111]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 46 112 23 56 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_23_56]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 46 112 23 56 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 46 118 (by decide) (by decide)
    change ramseyMaxGap ((46 : ℕ) : ℝ) 21 (((112 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_23_56]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 46 111 46 111 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 46 119 (by decide) (by decide)
    change ramseyMaxGap ((46 : ℕ) : ℝ) 21 (((111 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_46_111]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 46 74 23 37 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 46 156 (by decide) (by decide)
    change ramseyMaxGap ((46 : ℕ) : ℝ) 21 (((74 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_23_37]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 46 68 23 34 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 46 162 (by decide) (by decide)
    change ramseyMaxGap ((46 : ℕ) : ℝ) 21 (((68 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_23_34]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 46 8 23 4 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 46 222 (by decide) (by decide)
    change ramseyMaxGap ((46 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_23_4]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 46 6 23 3 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 46 224 (by decide) (by decide)
    change ramseyMaxGap ((46 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_23_3]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 46 5 46 5 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 46 225 (by decide) (by decide)
    change ramseyMaxGap ((46 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_46_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 46 4 23 2 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 46 226 (by decide) (by decide)
    change ramseyMaxGap ((46 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_23_2]
    norm_num [maximumGapScale]

theorem certified_period_46 :
    tablePeriodIntervals 46 accepted46 = rationalPeriodIntervals 46 :=
  exact_period_intervals 46 (by decide) accepted46 rejected46
    accepted_exact_46 admissible_46 checked_rejections_46 checked_keys_46
