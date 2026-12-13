import CertificateBounds

private theorem cover_0 : scaledColumnCheck 29 3 0 16295479200 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 29 3 1 16295479200 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 29 3 2 16295479200 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 29 3 3 16295479200 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 29 3 4 16295479200 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 29 3 5 16295479200 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 29 3 6 16295479200 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 29 3 7 16295479200 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 29 3 8 16295479200 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 29 3 9 16295479200 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 29 3 10 16295479200 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 29 3 11 16295479200 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 29 3 12 16295479200 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 29 3 13 16295479200 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 29 3 14 16295479200 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 29 3 15 16295479200 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 29 3 16 16295479200 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 29 3 17 16295479200 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 29 3 18 16295479200 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 29 3 19 16295479200 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 29 3 20 16295479200 = true := by
  decide +kernel

theorem exactSample_29_3 :
    ramseyMaxGap ((29 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ)/10) =
      ((16295479200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 29 3 (by decide) 16295479200 14200346160 (by decide) ?_ (by decide +kernel)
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
