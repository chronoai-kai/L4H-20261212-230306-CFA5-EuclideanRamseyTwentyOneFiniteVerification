import CertificateBounds

private theorem cover_0 : scaledColumnCheck 23 56 0 12570798240 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 23 56 1 12570798240 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 23 56 2 12570798240 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 23 56 3 12570798240 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 23 56 4 12570798240 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 23 56 5 12570798240 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 23 56 6 12570798240 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 23 56 7 12570798240 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 23 56 8 12570798240 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 23 56 9 12570798240 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 23 56 10 12570798240 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 23 56 11 12570798240 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 23 56 12 12570798240 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 23 56 13 12570798240 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 23 56 14 12570798240 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 23 56 15 12570798240 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 23 56 16 12570798240 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 23 56 17 12570798240 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 23 56 18 12570798240 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 23 56 19 12570798240 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 23 56 20 12570798240 = true := by
  decide +kernel

theorem exactSample_23_56 :
    ramseyMaxGap ((23 : ℕ) : ℝ) 21 (((56 : ℕ) : ℝ)/10) =
      ((12570798240 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 23 56 (by decide) 12570798240 6983776800 (by decide) ?_ (by decide +kernel)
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
