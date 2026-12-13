import periods.Period49Data
import normalized.Sample49_4
import normalized.Sample49_5
import normalized.Sample49_6
import normalized.Sample7_1
import normalized.Sample49_8
import normalized.Sample49_9
import normalized.Sample7_8
import normalized.Sample49_59
import normalized.Sample49_72
import normalized.Sample49_78
import normalized.Sample49_79
import normalized.Sample49_118

private theorem accepted_exact_49 : ∀ entry ∈ accepted49, tableEntryExact 49 entry := by
  intro entry member
  simp only [accepted49, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 49 4 49 4 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_49_4]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 49 5 49 5 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_49_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 49 6 49 6 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_49_6]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 49 7 7 1 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_7_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 49 8 49 8 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_49_8]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 49 9 49 9 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_49_9]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 49 56 7 8 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_7_8]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 49 59 49 59 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_49_59]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 49 72 49 72 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_49_72]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 49 78 49 78 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_49_78]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 49 79 49 79 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_49_79]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 49 118 49 118 (by decide) (by decide) (by decide)
    rw [scaled, exactSample_49_118]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 49 118 49 118 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 49 127 (by decide) (by decide)
    change ramseyMaxGap ((49 : ℕ) : ℝ) 21 (((118 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_49_118]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 49 79 49 79 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 49 166 (by decide) (by decide)
    change ramseyMaxGap ((49 : ℕ) : ℝ) 21 (((79 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_49_79]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 49 78 49 78 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 49 167 (by decide) (by decide)
    change ramseyMaxGap ((49 : ℕ) : ℝ) 21 (((78 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_49_78]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 49 72 49 72 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 49 173 (by decide) (by decide)
    change ramseyMaxGap ((49 : ℕ) : ℝ) 21 (((72 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_49_72]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 49 59 49 59 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 49 186 (by decide) (by decide)
    change ramseyMaxGap ((49 : ℕ) : ℝ) 21 (((59 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_49_59]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 49 56 7 8 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 49 189 (by decide) (by decide)
    change ramseyMaxGap ((49 : ℕ) : ℝ) 21 (((56 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_7_8]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 49 9 49 9 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 49 236 (by decide) (by decide)
    change ramseyMaxGap ((49 : ℕ) : ℝ) 21 (((9 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_49_9]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 49 8 49 8 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 49 237 (by decide) (by decide)
    change ramseyMaxGap ((49 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_49_8]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 49 7 7 1 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 49 238 (by decide) (by decide)
    change ramseyMaxGap ((49 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_7_1]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 49 6 49 6 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 49 239 (by decide) (by decide)
    change ramseyMaxGap ((49 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_49_6]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 49 5 49 5 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 49 240 (by decide) (by decide)
    change ramseyMaxGap ((49 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_49_5]
    norm_num [maximumGapScale]
  · unfold tableEntryExact
    have scaled := ramseySampleGap_scale 49 4 49 4 (by decide) (by decide) (by decide)
    have reflected := ramseySampleGap_reflect 49 241 (by decide) (by decide)
    change ramseyMaxGap ((49 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ) / 10) = _ at reflected
    rw [← reflected]
    rw [scaled, exactSample_49_4]
    norm_num [maximumGapScale]

theorem certified_period_49 :
    tablePeriodIntervals 49 accepted49 = rationalPeriodIntervals 49 :=
  exact_period_intervals 49 (by decide) accepted49 rejected49
    accepted_exact_49 admissible_49 checked_rejections_49 checked_keys_49
