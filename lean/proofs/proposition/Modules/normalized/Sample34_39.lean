import CertificateBounds

private theorem cover_0 : scaledColumnCheck 34 39 0 18490380480 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 34 39 1 18490380480 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 34 39 2 18490380480 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 34 39 3 18490380480 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 34 39 4 18490380480 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 34 39 5 18490380480 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 34 39 6 18490380480 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 34 39 7 18490380480 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 34 39 8 18490380480 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 34 39 9 18490380480 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 34 39 10 18490380480 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 34 39 11 18490380480 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 34 39 12 18490380480 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 34 39 13 18490380480 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 34 39 14 18490380480 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 34 39 15 18490380480 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 34 39 16 18490380480 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 34 39 17 18490380480 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 34 39 18 18490380480 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 34 39 19 18490380480 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 34 39 20 18490380480 = true := by
  decide +kernel

theorem exactSample_34_39 :
    ramseyMaxGap ((34 : ℕ) : ℝ) 21 (((39 : ℕ) : ℝ)/10) =
      ((18490380480 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 34 39 (by decide) 18490380480 48853181520 (by decide) ?_ (by decide +kernel)
  intro column
  fin_cases column
  · exact cover_0
  · exact cover_1
  · exact cover_2
  · exact cover_3
  · exact cover_4
  · exact cover_5
  · exact cover_6
  · exact cover_7
  · exact cover_8
  · exact cover_9
  · exact cover_10
  · exact cover_11
  · exact cover_12
  · exact cover_13
  · exact cover_14
  · exact cover_15
  · exact cover_16
  · exact cover_17
  · exact cover_18
  · exact cover_19
  · exact cover_20
