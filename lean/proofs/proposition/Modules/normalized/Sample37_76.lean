import CertificateBounds

private theorem cover_0 : scaledColumnCheck 37 76 0 20640940320 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 37 76 1 20640940320 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 37 76 2 20640940320 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 37 76 3 20640940320 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 37 76 4 20640940320 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 37 76 5 20640940320 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 37 76 6 20640940320 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 37 76 7 20640940320 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 37 76 8 20640940320 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 37 76 9 20640940320 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 37 76 10 20640940320 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 37 76 11 20640940320 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 37 76 12 20640940320 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 37 76 13 20640940320 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 37 76 14 20640940320 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 37 76 15 20640940320 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 37 76 16 20640940320 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 37 76 17 20640940320 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 37 76 18 20640940320 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 37 76 19 20640940320 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 37 76 20 20640940320 = true := by
  decide +kernel

theorem exactSample_37_76 :
    ramseyMaxGap ((37 : ℕ) : ℝ) 21 (((76 : ℕ) : ℝ)/10) =
      ((20640940320 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 37 76 (by decide) 20640940320 4035071040 (by decide) ?_ (by decide +kernel)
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
