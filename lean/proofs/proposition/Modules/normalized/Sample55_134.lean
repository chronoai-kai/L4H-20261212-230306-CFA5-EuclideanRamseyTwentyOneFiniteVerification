import CertificateBounds

private theorem cover_0 : scaledColumnCheck 55 134 0 30030240240 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 55 134 1 30030240240 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 55 134 2 30030240240 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 55 134 3 30030240240 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 55 134 4 30030240240 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 55 134 5 30030240240 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 55 134 6 30030240240 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 55 134 7 30030240240 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 55 134 8 30030240240 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 55 134 9 30030240240 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 55 134 10 30030240240 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 55 134 11 30030240240 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 55 134 12 30030240240 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 55 134 13 30030240240 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 55 134 14 30030240240 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 55 134 15 30030240240 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 55 134 16 30030240240 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 55 134 17 30030240240 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 55 134 18 30030240240 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 55 134 19 30030240240 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 55 134 20 30030240240 = true := by
  decide +kernel

theorem exactSample_55_134 :
    ramseyMaxGap ((55 : ℕ) : ℝ) 21 (((134 : ℕ) : ℝ)/10) =
      ((30030240240 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 55 134 (by decide) 30030240240 14665931280 (by decide) ?_ (by decide +kernel)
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
