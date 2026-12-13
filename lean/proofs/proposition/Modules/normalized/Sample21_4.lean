import CertificateBounds

private theorem cover_0 : scaledColumnCheck 21 4 0 11037106080 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 21 4 1 11037106080 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 21 4 2 11037106080 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 21 4 3 11037106080 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 21 4 4 11037106080 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 21 4 5 11037106080 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 21 4 6 11037106080 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 21 4 7 11037106080 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 21 4 8 11037106080 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 21 4 9 11037106080 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 21 4 10 11037106080 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 21 4 11 11037106080 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 21 4 12 11037106080 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 21 4 13 11037106080 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 21 4 14 11037106080 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 21 4 15 11037106080 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 21 4 16 11037106080 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 21 4 17 11037106080 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 21 4 18 11037106080 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 21 4 19 11037106080 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 21 4 20 11037106080 = true := by
  decide +kernel

theorem exactSample_21_4 :
    ramseyMaxGap ((21 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ)/10) =
      ((11037106080 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 21 4 (by decide) 11037106080 28318530240 (by decide) ?_ (by decide +kernel)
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
