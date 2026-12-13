import CertificateBounds

private theorem cover_0 : scaledColumnCheck 50 9 0 26797010240 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 50 9 1 26797010240 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 50 9 2 26797010240 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 50 9 3 26797010240 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 50 9 4 26797010240 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 50 9 5 26797010240 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 50 9 6 26797010240 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 50 9 7 26797010240 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 50 9 8 26797010240 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 50 9 9 26797010240 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 50 9 10 26797010240 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 50 9 11 26797010240 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 50 9 12 26797010240 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 50 9 13 26797010240 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 50 9 14 26797010240 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 50 9 15 26797010240 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 50 9 16 26797010240 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 50 9 17 26797010240 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 50 9 18 26797010240 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 50 9 19 26797010240 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 50 9 20 26797010240 = true := by
  decide +kernel

theorem exactSample_50_9 :
    ramseyMaxGap ((50 : ℕ) : ℝ) 21 (((9 : ℕ) : ℝ)/10) =
      ((26797010240 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 50 9 (by decide) 26797010240 68027159200 (by decide) ?_ (by decide +kernel)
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
