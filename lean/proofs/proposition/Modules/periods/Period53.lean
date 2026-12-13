import periods.Period53Data
import normalized.Sample53_4
import normalized.Sample53_5
import normalized.Sample53_6
import normalized.Sample53_7
import normalized.Sample53_9
import normalized.Sample53_10
import normalized.Sample53_20
import normalized.Sample53_61
import normalized.Sample53_64
import normalized.Sample53_78
import normalized.Sample53_85
import normalized.Sample53_127
import normalized.Sample53_128
import normalized.Sample53_129

private theorem accepted_exact_53 : ∀ entry ∈ accepted53, tableEntryExact 53 entry := by
  intro entry member
  simp only [accepted53, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 53 4 53 4 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_53_4]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 53 5 53 5 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_53_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 53 6 53 6 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_53_6]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 53 7 53 7 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_53_7]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 53 9 53 9 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_53_9]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 53 10 53 10 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_53_10]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 53 20 53 20 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_53_20]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 53 61 53 61 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_53_61]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 53 64 53 64 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_53_64]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 53 78 53 78 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_53_78]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 53 85 53 85 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_53_85]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 53 127 53 127 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_53_127]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 53 128 53 128 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_53_128]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 53 129 53 129 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_53_129]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 53 129 53 129 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 53 136 (by decide) (by decide)
    change ramseyMaxGap ((53 : ℕ) : ℝ) 21 (((129 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_53_129]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 53 128 53 128 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 53 137 (by decide) (by decide)
    change ramseyMaxGap ((53 : ℕ) : ℝ) 21 (((128 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_53_128]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 53 127 53 127 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 53 138 (by decide) (by decide)
    change ramseyMaxGap ((53 : ℕ) : ℝ) 21 (((127 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_53_127]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 53 85 53 85 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 53 180 (by decide) (by decide)
    change ramseyMaxGap ((53 : ℕ) : ℝ) 21 (((85 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_53_85]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 53 78 53 78 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 53 187 (by decide) (by decide)
    change ramseyMaxGap ((53 : ℕ) : ℝ) 21 (((78 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_53_78]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 53 64 53 64 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 53 201 (by decide) (by decide)
    change ramseyMaxGap ((53 : ℕ) : ℝ) 21 (((64 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_53_64]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 53 61 53 61 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 53 204 (by decide) (by decide)
    change ramseyMaxGap ((53 : ℕ) : ℝ) 21 (((61 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_53_61]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 53 20 53 20 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 53 245 (by decide) (by decide)
    change ramseyMaxGap ((53 : ℕ) : ℝ) 21 (((20 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_53_20]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 53 10 53 10 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 53 255 (by decide) (by decide)
    change ramseyMaxGap ((53 : ℕ) : ℝ) 21 (((10 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_53_10]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 53 9 53 9 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 53 256 (by decide) (by decide)
    change ramseyMaxGap ((53 : ℕ) : ℝ) 21 (((9 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_53_9]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 53 7 53 7 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 53 258 (by decide) (by decide)
    change ramseyMaxGap ((53 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_53_7]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 53 6 53 6 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 53 259 (by decide) (by decide)
    change ramseyMaxGap ((53 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_53_6]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 53 5 53 5 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 53 260 (by decide) (by decide)
    change ramseyMaxGap ((53 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_53_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 53 4 53 4 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 53 261 (by decide) (by decide)
    change ramseyMaxGap ((53 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_53_4]
    norm_num [maximumGapScale]

theorem certified_period_53 :
    tablePeriodIntervals 53 accepted53 = rationalPeriodIntervals 53 :=
  exact_period_intervals 53 (by decide) accepted53 rejected53
    accepted_exact_53 admissible_53 checked_rejections_53 checked_keys_53
