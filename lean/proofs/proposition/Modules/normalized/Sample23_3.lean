import CertificateBounds

private theorem cover_0 : scaledColumnCheck 23 3 0 11290439160 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 23 3 1 11290439160 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 23 3 2 11290439160 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 23 3 3 11290439160 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 23 3 4 11290439160 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 23 3 5 11290439160 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 23 3 6 11290439160 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 23 3 7 11290439160 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 23 3 8 11290439160 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 23 3 9 11290439160 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 23 3 10 11290439160 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 23 3 11 11290439160 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 23 3 12 11290439160 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 23 3 13 11290439160 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 23 3 14 11290439160 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 23 3 15 11290439160 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 23 3 16 11290439160 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 23 3 17 11290439160 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 23 3 18 11290439160 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 23 3 19 11290439160 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 23 3 20 11290439160 = true := by
  decide +kernel

theorem exactSample_23_3 :
    ramseyMaxGap ((23 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ)/10) =
      ((11290439160 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 23 3 (by decide) 11290439160 34569695160 (by decide) ?_ (by decide +kernel)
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
