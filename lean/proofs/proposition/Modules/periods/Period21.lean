import periods.Period21Data
import normalized.Sample21_2
import normalized.Sample7_1
import normalized.Sample21_4
import normalized.Sample21_8
import normalized.Sample7_8
import normalized.Sample21_31

private theorem accepted_exact_21 : ∀ entry ∈ accepted21, tableEntryExact 21 entry := by
  intro entry member
  simp only [accepted21, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 21 2 21 2 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_21_2]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 21 3 7 1 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_7_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 21 4 21 4 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_21_4]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 21 8 21 8 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_21_8]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 21 24 7 8 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_7_8]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 21 31 21 31 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_21_31]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 21 31 21 31 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 21 74 (by decide) (by decide)
    change ramseyMaxGap ((21 : ℕ) : ℝ) 21 (((31 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_21_31]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 21 24 7 8 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 21 81 (by decide) (by decide)
    change ramseyMaxGap ((21 : ℕ) : ℝ) 21 (((24 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_7_8]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 21 8 21 8 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 21 97 (by decide) (by decide)
    change ramseyMaxGap ((21 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_21_8]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 21 4 21 4 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 21 101 (by decide) (by decide)
    change ramseyMaxGap ((21 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_21_4]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 21 3 7 1 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 21 102 (by decide) (by decide)
    change ramseyMaxGap ((21 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_7_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 21 2 21 2 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 21 103 (by decide) (by decide)
    change ramseyMaxGap ((21 : ℕ) : ℝ) 21 (((2 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_21_2]
    norm_num [maximumGapScale]

theorem certified_period_21 :
    tablePeriodIntervals 21 accepted21 = rationalPeriodIntervals 21 :=
  exact_period_intervals 21 (by decide) accepted21 rejected21
    accepted_exact_21 admissible_21 checked_rejections_21 checked_keys_21
