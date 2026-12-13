import periods.Period42Data
import normalized.Sample21_2
import normalized.Sample42_5
import normalized.Sample7_1
import normalized.Sample6_1
import normalized.Sample21_4
import normalized.Sample21_8
import normalized.Sample7_8
import normalized.Sample21_31
import normalized.Sample42_67

private theorem accepted_exact_42 : ∀ entry ∈ accepted42, tableEntryExact 42 entry := by
  intro entry member
  simp only [accepted42, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 42 4 21 2 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_21_2]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 42 5 42 5 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_42_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 42 6 7 1 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_7_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 42 7 6 1 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_6_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 42 8 21 4 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_21_4]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 42 16 21 8 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_21_8]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 42 48 7 8 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_7_8]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 42 62 21 31 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_21_31]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 42 67 42 67 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_42_67]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 42 67 42 67 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 42 143 (by decide) (by decide)
    change ramseyMaxGap ((42 : ℕ) : ℝ) 21 (((67 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_42_67]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 42 62 21 31 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 42 148 (by decide) (by decide)
    change ramseyMaxGap ((42 : ℕ) : ℝ) 21 (((62 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_21_31]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 42 48 7 8 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 42 162 (by decide) (by decide)
    change ramseyMaxGap ((42 : ℕ) : ℝ) 21 (((48 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_7_8]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 42 16 21 8 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 42 194 (by decide) (by decide)
    change ramseyMaxGap ((42 : ℕ) : ℝ) 21 (((16 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_21_8]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 42 8 21 4 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 42 202 (by decide) (by decide)
    change ramseyMaxGap ((42 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_21_4]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 42 7 6 1 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 42 203 (by decide) (by decide)
    change ramseyMaxGap ((42 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_6_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 42 6 7 1 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 42 204 (by decide) (by decide)
    change ramseyMaxGap ((42 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_7_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 42 5 42 5 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 42 205 (by decide) (by decide)
    change ramseyMaxGap ((42 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_42_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 42 4 21 2 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 42 206 (by decide) (by decide)
    change ramseyMaxGap ((42 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_21_2]
    norm_num [maximumGapScale]

theorem certified_period_42 :
    tablePeriodIntervals 42 accepted42 = rationalPeriodIntervals 42 :=
  exact_period_intervals 42 (by decide) accepted42 rejected42
    accepted_exact_42 admissible_42 checked_rejections_42 checked_keys_42
