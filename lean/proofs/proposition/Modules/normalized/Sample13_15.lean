import CertificateBounds

private theorem cover_0 : scaledColumnCheck 13 15 0 7316337600 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 13 15 1 7316337600 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 13 15 2 7316337600 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 13 15 3 7316337600 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 13 15 4 7316337600 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 13 15 5 7316337600 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 13 15 6 7316337600 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 13 15 7 7316337600 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 13 15 8 7316337600 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 13 15 9 7316337600 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 13 15 10 7316337600 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 13 15 11 7316337600 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 13 15 12 7316337600 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 13 15 13 7316337600 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 13 15 14 7316337600 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 13 15 15 7316337600 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 13 15 16 7316337600 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 13 15 17 7316337600 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 13 15 18 7316337600 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 13 15 19 7316337600 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 13 15 20 7316337600 = true := by
  decide +kernel

theorem exactSample_13_15 :
    ramseyMaxGap ((13 : ℕ) : ℝ) 21 (((15 : ℕ) : ℝ)/10) =
      ((7316337600 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 13 15 (by decide) 7316337600 18124563600 (by decide) ?_ (by decide +kernel)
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
