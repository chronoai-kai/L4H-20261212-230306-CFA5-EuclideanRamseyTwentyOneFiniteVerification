import CertificateBounds

private theorem cover_0 : scaledColumnCheck 60 11 0 32125373280 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 60 11 1 32125373280 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 60 11 2 32125373280 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 60 11 3 32125373280 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 60 11 4 32125373280 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 60 11 5 32125373280 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 60 11 6 32125373280 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 60 11 7 32125373280 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 60 11 8 32125373280 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 60 11 9 32125373280 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 60 11 10 32125373280 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 60 11 11 32125373280 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 60 11 12 32125373280 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 60 11 13 32125373280 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 60 11 14 32125373280 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 60 11 15 32125373280 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 60 11 16 32125373280 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 60 11 17 32125373280 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 60 11 18 32125373280 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 60 11 19 32125373280 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 60 11 20 32125373280 = true := by
  decide +kernel

theorem exactSample_60_11 :
    ramseyMaxGap ((60 : ℕ) : ℝ) 21 (((11 : ℕ) : ℝ)/10) =
      ((32125373280 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 60 11 (by decide) 32125373280 80779018320 (by decide) ?_ (by decide +kernel)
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
