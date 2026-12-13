import CertificateBounds

private theorem cover_0 : scaledColumnCheck 8 1 0 3990729600 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 8 1 1 3990729600 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 8 1 2 3990729600 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 8 1 3 3990729600 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 8 1 4 3990729600 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 8 1 5 3990729600 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 8 1 6 3990729600 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 8 1 7 3990729600 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 8 1 8 3990729600 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 8 1 9 3990729600 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 8 1 10 3990729600 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 8 1 11 3990729600 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 8 1 12 3990729600 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 8 1 13 3990729600 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 8 1 14 3990729600 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 8 1 15 3990729600 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 8 1 16 3990729600 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 8 1 17 3990729600 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 8 1 18 3990729600 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 8 1 19 3990729600 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 8 1 20 3990729600 = true := by
  decide +kernel

theorem exactSample_8_1 :
    ramseyMaxGap ((8 : ℕ) : ℝ) 21 (((1 : ℕ) : ℝ)/10) =
      ((3990729600 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 8 1 (by decide) 3990729600 3325608000 (by decide) ?_ (by decide +kernel)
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
