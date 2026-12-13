import CertificateBounds

private theorem cover_0 : scaledColumnCheck 33 4 0 17625722400 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 33 4 1 17625722400 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 33 4 2 17625722400 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 33 4 3 17625722400 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 33 4 4 17625722400 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 33 4 5 17625722400 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 33 4 6 17625722400 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 33 4 7 17625722400 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 33 4 8 17625722400 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 33 4 9 17625722400 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 33 4 10 17625722400 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 33 4 11 17625722400 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 33 4 12 17625722400 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 33 4 13 17625722400 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 33 4 14 17625722400 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 33 4 15 17625722400 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 33 4 16 17625722400 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 33 4 17 17625722400 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 33 4 18 17625722400 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 33 4 19 17625722400 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 33 4 20 17625722400 = true := by
  decide +kernel

theorem exactSample_33_4 :
    ramseyMaxGap ((33 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ)/10) =
      ((17625722400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 33 4 (by decide) 17625722400 14300114400 (by decide) ?_ (by decide +kernel)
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
