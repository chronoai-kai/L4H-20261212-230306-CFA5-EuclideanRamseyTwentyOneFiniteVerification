import CertificateBounds

private theorem cover_0 : scaledColumnCheck 43 8 0 21882500640 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 43 8 1 21882500640 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 43 8 2 21882500640 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 43 8 3 21882500640 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 43 8 4 21882500640 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 43 8 5 21882500640 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 43 8 6 21882500640 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 43 8 7 21882500640 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 43 8 8 21882500640 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 43 8 9 21882500640 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 43 8 10 21882500640 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 43 8 11 21882500640 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 43 8 12 21882500640 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 43 8 13 21882500640 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 43 8 14 21882500640 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 43 8 15 21882500640 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 43 8 16 21882500640 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 43 8 17 21882500640 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 43 8 18 21882500640 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 43 8 19 21882500640 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 43 8 20 21882500640 = true := by
  decide +kernel

theorem exactSample_43_8 :
    ramseyMaxGap ((43 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ)/10) =
      ((21882500640 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 43 8 (by decide) 21882500640 57266969760 (by decide) ?_ (by decide +kernel)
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
