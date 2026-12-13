import periods.Period62Data
import normalized.Sample62_5
import normalized.Sample31_3
import normalized.Sample62_7
import normalized.Sample31_4
import normalized.Sample62_9
import normalized.Sample31_5
import normalized.Sample62_11
import normalized.Sample31_6
import normalized.Sample62_71
import normalized.Sample62_73
import normalized.Sample31_46
import normalized.Sample62_99
import normalized.Sample31_50
import normalized.Sample31_75
import normalized.Sample62_151

private theorem accepted_exact_62 : ∀ entry ∈ accepted62, tableEntryExact 62 entry := by
  intro entry member
  simp only [accepted62, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 62 5 62 5 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_62_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 62 6 31 3 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_31_3]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 62 7 62 7 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_62_7]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 62 8 31 4 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_31_4]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 62 9 62 9 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_62_9]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 62 10 31 5 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_31_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 62 11 62 11 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_62_11]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 62 12 31 6 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_31_6]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 62 71 62 71 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_62_71]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 62 73 62 73 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_62_73]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 62 92 31 46 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_31_46]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 62 99 62 99 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_62_99]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 62 100 31 50 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_31_50]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 62 150 31 75 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_31_75]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 62 151 62 151 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_62_151]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 62 151 62 151 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 62 159 (by decide) (by decide)
    change ramseyMaxGap ((62 : ℕ) : ℝ) 21 (((151 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_62_151]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 62 150 31 75 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 62 160 (by decide) (by decide)
    change ramseyMaxGap ((62 : ℕ) : ℝ) 21 (((150 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_31_75]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 62 100 31 50 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 62 210 (by decide) (by decide)
    change ramseyMaxGap ((62 : ℕ) : ℝ) 21 (((100 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_31_50]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 62 99 62 99 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 62 211 (by decide) (by decide)
    change ramseyMaxGap ((62 : ℕ) : ℝ) 21 (((99 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_62_99]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 62 92 31 46 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 62 218 (by decide) (by decide)
    change ramseyMaxGap ((62 : ℕ) : ℝ) 21 (((92 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_31_46]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 62 73 62 73 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 62 237 (by decide) (by decide)
    change ramseyMaxGap ((62 : ℕ) : ℝ) 21 (((73 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_62_73]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 62 71 62 71 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 62 239 (by decide) (by decide)
    change ramseyMaxGap ((62 : ℕ) : ℝ) 21 (((71 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_62_71]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 62 12 31 6 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 62 298 (by decide) (by decide)
    change ramseyMaxGap ((62 : ℕ) : ℝ) 21 (((12 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_31_6]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 62 11 62 11 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 62 299 (by decide) (by decide)
    change ramseyMaxGap ((62 : ℕ) : ℝ) 21 (((11 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_62_11]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 62 10 31 5 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 62 300 (by decide) (by decide)
    change ramseyMaxGap ((62 : ℕ) : ℝ) 21 (((10 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_31_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 62 9 62 9 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 62 301 (by decide) (by decide)
    change ramseyMaxGap ((62 : ℕ) : ℝ) 21 (((9 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_62_9]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 62 8 31 4 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 62 302 (by decide) (by decide)
    change ramseyMaxGap ((62 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_31_4]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 62 7 62 7 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 62 303 (by decide) (by decide)
    change ramseyMaxGap ((62 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_62_7]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 62 6 31 3 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 62 304 (by decide) (by decide)
    change ramseyMaxGap ((62 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_31_3]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 62 5 62 5 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 62 305 (by decide) (by decide)
    change ramseyMaxGap ((62 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_62_5]
    norm_num [maximumGapScale]

theorem certified_period_62 :
    tablePeriodIntervals 62 accepted62 = rationalPeriodIntervals 62 :=
  exact_period_intervals 62 (by decide) accepted62 rejected62
    accepted_exact_62 admissible_62 checked_rejections_62 checked_keys_62
