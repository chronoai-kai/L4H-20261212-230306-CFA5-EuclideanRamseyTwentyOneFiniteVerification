import CertificateBounds

private theorem cover_0 : scaledColumnCheck 39 7 0 20640940320 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 39 7 1 20640940320 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 39 7 2 20640940320 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 39 7 3 20640940320 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 39 7 4 20640940320 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 39 7 5 20640940320 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 39 7 6 20640940320 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 39 7 7 20640940320 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 39 7 8 20640940320 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 39 7 9 20640940320 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 39 7 10 20640940320 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 39 7 11 20640940320 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 39 7 12 20640940320 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 39 7 13 20640940320 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 39 7 14 20640940320 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 39 7 15 20640940320 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 39 7 16 20640940320 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 39 7 17 20640940320 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 39 7 18 20640940320 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 39 7 19 20640940320 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 39 7 20 20640940320 = true := by
  decide +kernel

theorem exactSample_39_7 :
    ramseyMaxGap ((39 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((20640940320 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 39 7 (by decide) 20640940320 53154301200 (by decide) ?_ (by decide +kernel)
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
