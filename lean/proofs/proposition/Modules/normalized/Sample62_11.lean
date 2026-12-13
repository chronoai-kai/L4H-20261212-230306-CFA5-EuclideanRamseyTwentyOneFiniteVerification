import CertificateBounds

private theorem cover_0 : scaledColumnCheck 62 11 0 31142471360 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 62 11 1 31142471360 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 62 11 2 31142471360 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 62 11 3 31142471360 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 62 11 4 31142471360 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 62 11 5 31142471360 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 62 11 6 31142471360 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 62 11 7 31142471360 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 62 11 8 31142471360 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 62 11 9 31142471360 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 62 11 10 31142471360 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 62 11 11 31142471360 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 62 11 12 31142471360 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 62 11 13 31142471360 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 62 11 14 31142471360 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 62 11 15 31142471360 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 62 11 16 31142471360 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 62 11 17 31142471360 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 62 11 18 31142471360 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 62 11 19 31142471360 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 62 11 20 31142471360 = true := by
  decide +kernel

theorem exactSample_62_11 :
    ramseyMaxGap ((62 : ℕ) : ℝ) 21 (((11 : ℕ) : ℝ)/10) =
      ((31142471360 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 62 11 (by decide) 31142471360 85098613600 (by decide) ?_ (by decide +kernel)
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
