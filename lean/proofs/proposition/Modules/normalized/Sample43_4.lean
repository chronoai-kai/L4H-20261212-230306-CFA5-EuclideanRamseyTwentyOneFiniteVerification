import CertificateBounds

private theorem cover_0 : scaledColumnCheck 43 4 0 20540520000 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 43 4 1 20540520000 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 43 4 2 20540520000 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 43 4 3 20540520000 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 43 4 4 20540520000 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 43 4 5 20540520000 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 43 4 6 20540520000 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 43 4 7 20540520000 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 43 4 8 20540520000 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 43 4 9 20540520000 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 43 4 10 20540520000 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 43 4 11 20540520000 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 43 4 12 20540520000 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 43 4 13 20540520000 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 43 4 14 20540520000 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 43 4 15 20540520000 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 43 4 16 20540520000 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 43 4 17 20540520000 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 43 4 18 20540520000 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 43 4 19 20540520000 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 43 4 20 20540520000 = true := by
  decide +kernel

theorem exactSample_43_4 :
    ramseyMaxGap ((43 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ)/10) =
      ((20540520000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 43 4 (by decide) 20540520000 25689343680 (by decide) ?_ (by decide +kernel)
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
