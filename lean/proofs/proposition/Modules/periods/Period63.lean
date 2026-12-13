import periods.Period63Data
import normalized.Sample63_5
import normalized.Sample21_2
import normalized.Sample9_1
import normalized.Sample63_8
import normalized.Sample7_1
import normalized.Sample63_10
import normalized.Sample63_11
import normalized.Sample21_4
import normalized.Sample21_8
import normalized.Sample7_8
import normalized.Sample63_76
import normalized.Sample21_31
import normalized.Sample63_101
import normalized.Sample63_152

private theorem accepted_exact_63 : ∀ entry ∈ accepted63, tableEntryExact 63 entry := by
  intro entry member
  simp only [accepted63, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 63 5 63 5 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_63_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 63 6 21 2 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_21_2]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 63 7 9 1 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_9_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 63 8 63 8 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_63_8]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 63 9 7 1 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_7_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 63 10 63 10 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_63_10]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 63 11 63 11 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_63_11]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 63 12 21 4 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_21_4]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 63 24 21 8 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_21_8]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 63 72 7 8 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_7_8]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 63 76 63 76 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_63_76]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 63 93 21 31 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_21_31]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 63 101 63 101 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_63_101]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 63 152 63 152 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_63_152]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 63 152 63 152 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 63 163 (by decide) (by decide)
    change ramseyMaxGap ((63 : ℕ) : ℝ) 21 (((152 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_63_152]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 63 101 63 101 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 63 214 (by decide) (by decide)
    change ramseyMaxGap ((63 : ℕ) : ℝ) 21 (((101 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_63_101]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 63 93 21 31 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 63 222 (by decide) (by decide)
    change ramseyMaxGap ((63 : ℕ) : ℝ) 21 (((93 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_21_31]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 63 76 63 76 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 63 239 (by decide) (by decide)
    change ramseyMaxGap ((63 : ℕ) : ℝ) 21 (((76 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_63_76]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 63 72 7 8 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 63 243 (by decide) (by decide)
    change ramseyMaxGap ((63 : ℕ) : ℝ) 21 (((72 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_7_8]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 63 24 21 8 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 63 291 (by decide) (by decide)
    change ramseyMaxGap ((63 : ℕ) : ℝ) 21 (((24 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_21_8]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 63 12 21 4 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 63 303 (by decide) (by decide)
    change ramseyMaxGap ((63 : ℕ) : ℝ) 21 (((12 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_21_4]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 63 11 63 11 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 63 304 (by decide) (by decide)
    change ramseyMaxGap ((63 : ℕ) : ℝ) 21 (((11 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_63_11]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 63 10 63 10 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 63 305 (by decide) (by decide)
    change ramseyMaxGap ((63 : ℕ) : ℝ) 21 (((10 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_63_10]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 63 9 7 1 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 63 306 (by decide) (by decide)
    change ramseyMaxGap ((63 : ℕ) : ℝ) 21 (((9 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_7_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 63 8 63 8 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 63 307 (by decide) (by decide)
    change ramseyMaxGap ((63 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_63_8]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 63 7 9 1 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 63 308 (by decide) (by decide)
    change ramseyMaxGap ((63 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_9_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 63 6 21 2 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 63 309 (by decide) (by decide)
    change ramseyMaxGap ((63 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_21_2]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 63 5 63 5 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 63 310 (by decide) (by decide)
    change ramseyMaxGap ((63 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_63_5]
    norm_num [maximumGapScale]

theorem certified_period_63 :
    tablePeriodIntervals 63 accepted63 = rationalPeriodIntervals 63 :=
  exact_period_intervals 63 (by decide) accepted63 rejected63
    accepted_exact_63 admissible_63 checked_rejections_63 checked_keys_63
