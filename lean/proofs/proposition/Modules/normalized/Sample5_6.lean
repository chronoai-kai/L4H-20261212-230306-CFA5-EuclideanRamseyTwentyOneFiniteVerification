import CertificateBounds

private theorem cover_0 : scaledColumnCheck 5 6 0 2826766800 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 5 6 1 2826766800 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 5 6 2 2826766800 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 5 6 3 2826766800 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 5 6 4 2826766800 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 5 6 5 2826766800 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 5 6 6 2826766800 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 5 6 7 2826766800 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 5 6 8 2826766800 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 5 6 9 2826766800 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 5 6 10 2826766800 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 5 6 11 2826766800 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 5 6 12 2826766800 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 5 6 13 2826766800 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 5 6 14 2826766800 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 5 6 15 2826766800 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 5 6 16 2826766800 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 5 6 17 2826766800 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 5 6 18 2826766800 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 5 6 19 2826766800 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 5 6 20 2826766800 = true := by
  decide +kernel

theorem exactSample_5_6 :
    ramseyMaxGap ((5 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ)/10) =
      ((2826766800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 5 6 (by decide) 2826766800 565353360 (by decide) ?_ (by decide +kernel)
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
