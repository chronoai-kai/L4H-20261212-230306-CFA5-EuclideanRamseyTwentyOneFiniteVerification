import CertificateBounds

private theorem cover_0 : scaledColumnCheck 29 43 0 15364308960 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 29 43 1 15364308960 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 29 43 2 15364308960 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 29 43 3 15364308960 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 29 43 4 15364308960 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 29 43 5 15364308960 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 29 43 6 15364308960 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 29 43 7 15364308960 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 29 43 8 15364308960 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 29 43 9 15364308960 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 29 43 10 15364308960 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 29 43 11 15364308960 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 29 43 12 15364308960 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 29 43 13 15364308960 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 29 43 14 15364308960 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 29 43 15 15364308960 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 29 43 16 15364308960 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 29 43 17 15364308960 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 29 43 18 15364308960 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 29 43 19 15364308960 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 29 43 20 15364308960 = true := by
  decide +kernel

theorem exactSample_29_43 :
    ramseyMaxGap ((29 : ℕ) : ℝ) 21 (((43 : ℕ) : ℝ)/10) =
      ((15364308960 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 29 43 (by decide) 15364308960 12338005680 (by decide) ?_ (by decide +kernel)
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
