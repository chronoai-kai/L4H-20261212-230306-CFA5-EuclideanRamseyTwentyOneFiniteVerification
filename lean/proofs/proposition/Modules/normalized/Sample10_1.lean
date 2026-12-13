import CertificateBounds

private theorem cover_0 : scaledColumnCheck 10 1 0 5587021440 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 10 1 1 5587021440 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 10 1 2 5587021440 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 10 1 3 5587021440 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 10 1 4 5587021440 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 10 1 5 5587021440 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 10 1 6 5587021440 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 10 1 7 5587021440 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 10 1 8 5587021440 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 10 1 9 5587021440 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 10 1 10 5587021440 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 10 1 11 5587021440 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 10 1 12 5587021440 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 10 1 13 5587021440 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 10 1 14 5587021440 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 10 1 15 5587021440 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 10 1 16 5587021440 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 10 1 17 5587021440 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 10 1 18 5587021440 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 10 1 19 5587021440 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 10 1 20 5587021440 = true := by
  decide +kernel

theorem exactSample_10_1 :
    ramseyMaxGap ((10 : ℕ) : ℝ) 21 (((1 : ℕ) : ℝ)/10) =
      ((5587021440 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 10 1 (by decide) 5587021440 5587021440 (by decide) ?_ (by decide +kernel)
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
