import periods.Period47Data
import normalized.Sample47_4
import normalized.Sample47_5
import normalized.Sample47_6
import normalized.Sample47_8
import normalized.Sample47_9
import normalized.Sample47_18
import normalized.Sample47_75
import normalized.Sample47_76

private theorem accepted_exact_47 : ∀ entry ∈ accepted47, tableEntryExact 47 entry := by
  intro entry member
  simp only [accepted47, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 47 4 47 4 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_47_4]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 47 5 47 5 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_47_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 47 6 47 6 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_47_6]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 47 8 47 8 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_47_8]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 47 9 47 9 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_47_9]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 47 18 47 18 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_47_18]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 47 75 47 75 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_47_75]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 47 76 47 76 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_47_76]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 47 76 47 76 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 47 159 (by decide) (by decide)
    change ramseyMaxGap ((47 : ℕ) : ℝ) 21 (((76 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_47_76]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 47 75 47 75 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 47 160 (by decide) (by decide)
    change ramseyMaxGap ((47 : ℕ) : ℝ) 21 (((75 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_47_75]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 47 18 47 18 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 47 217 (by decide) (by decide)
    change ramseyMaxGap ((47 : ℕ) : ℝ) 21 (((18 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_47_18]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 47 9 47 9 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 47 226 (by decide) (by decide)
    change ramseyMaxGap ((47 : ℕ) : ℝ) 21 (((9 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_47_9]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 47 8 47 8 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 47 227 (by decide) (by decide)
    change ramseyMaxGap ((47 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_47_8]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 47 6 47 6 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 47 229 (by decide) (by decide)
    change ramseyMaxGap ((47 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_47_6]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 47 5 47 5 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 47 230 (by decide) (by decide)
    change ramseyMaxGap ((47 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_47_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 47 4 47 4 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 47 231 (by decide) (by decide)
    change ramseyMaxGap ((47 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_47_4]
    norm_num [maximumGapScale]

theorem certified_period_47 :
    tablePeriodIntervals 47 accepted47 = rationalPeriodIntervals 47 :=
  exact_period_intervals 47 (by decide) accepted47 rejected47
    accepted_exact_47 admissible_47 checked_rejections_47 checked_keys_47
