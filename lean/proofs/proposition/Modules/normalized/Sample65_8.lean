import CertificateBounds

private theorem cover_0 : scaledColumnCheck 65 8 0 33588640800 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 65 8 1 33588640800 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 65 8 2 33588640800 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 65 8 3 33588640800 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 65 8 4 33588640800 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 65 8 5 33588640800 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 65 8 6 33588640800 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 65 8 7 33588640800 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 65 8 8 33588640800 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 65 8 9 33588640800 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 65 8 10 33588640800 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 65 8 11 33588640800 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 65 8 12 33588640800 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 65 8 13 33588640800 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 65 8 14 33588640800 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 65 8 15 33588640800 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 65 8 16 33588640800 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 65 8 17 33588640800 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 65 8 18 33588640800 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 65 8 19 33588640800 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 65 8 20 33588640800 = true := by
  decide +kernel

theorem exactSample_65_8 :
    ramseyMaxGap ((65 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ)/10) =
      ((33588640800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 65 8 (by decide) 33588640800 27602546400 (by decide) ?_ (by decide +kernel)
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
