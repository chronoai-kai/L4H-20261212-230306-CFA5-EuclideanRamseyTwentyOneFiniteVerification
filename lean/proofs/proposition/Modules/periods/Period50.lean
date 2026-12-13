import periods.Period50Data
import normalized.Sample25_2
import normalized.Sample10_1
import normalized.Sample25_3
import normalized.Sample50_7
import normalized.Sample25_4
import normalized.Sample50_9
import normalized.Sample50_19
import normalized.Sample50_57
import normalized.Sample25_37
import normalized.Sample5_8

private theorem accepted_exact_50 : ∀ entry ∈ accepted50, tableEntryExact 50 entry := by
  intro entry member
  simp only [accepted50, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 50 4 25 2 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_25_2]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 50 5 10 1 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_10_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 50 6 25 3 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_25_3]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 50 7 50 7 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_50_7]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 50 8 25 4 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_25_4]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 50 9 50 9 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_50_9]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 50 19 50 19 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_50_19]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 50 57 50 57 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_50_57]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 50 74 25 37 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_25_37]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 50 80 5 8 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_5_8]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 50 80 5 8 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 50 170 (by decide) (by decide)
    change ramseyMaxGap ((50 : ℕ) : ℝ) 21 (((80 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_5_8]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 50 74 25 37 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 50 176 (by decide) (by decide)
    change ramseyMaxGap ((50 : ℕ) : ℝ) 21 (((74 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_25_37]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 50 57 50 57 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 50 193 (by decide) (by decide)
    change ramseyMaxGap ((50 : ℕ) : ℝ) 21 (((57 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_50_57]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 50 19 50 19 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 50 231 (by decide) (by decide)
    change ramseyMaxGap ((50 : ℕ) : ℝ) 21 (((19 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_50_19]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 50 9 50 9 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 50 241 (by decide) (by decide)
    change ramseyMaxGap ((50 : ℕ) : ℝ) 21 (((9 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_50_9]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 50 8 25 4 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 50 242 (by decide) (by decide)
    change ramseyMaxGap ((50 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_25_4]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 50 7 50 7 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 50 243 (by decide) (by decide)
    change ramseyMaxGap ((50 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_50_7]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 50 6 25 3 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 50 244 (by decide) (by decide)
    change ramseyMaxGap ((50 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_25_3]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 50 5 10 1 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 50 245 (by decide) (by decide)
    change ramseyMaxGap ((50 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_10_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 50 4 25 2 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 50 246 (by decide) (by decide)
    change ramseyMaxGap ((50 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_25_2]
    norm_num [maximumGapScale]

theorem certified_period_50 :
    tablePeriodIntervals 50 accepted50 = rationalPeriodIntervals 50 :=
  exact_period_intervals 50 (by decide) accepted50 rejected50
    accepted_exact_50 admissible_50 checked_rejections_50 checked_keys_50
