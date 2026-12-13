import CertificateBounds

private theorem cover_0 : scaledColumnCheck 19 28 0 9976824000 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 19 28 1 9976824000 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 19 28 2 9976824000 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 19 28 3 9976824000 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 19 28 4 9976824000 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 19 28 5 9976824000 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 19 28 6 9976824000 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 19 28 7 9976824000 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 19 28 8 9976824000 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 19 28 9 9976824000 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 19 28 10 9976824000 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 19 28 11 9976824000 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 19 28 12 9976824000 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 19 28 13 9976824000 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 19 28 14 9976824000 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 19 28 15 9976824000 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 19 28 16 9976824000 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 19 28 17 9976824000 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 19 28 18 9976824000 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 19 28 19 9976824000 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 19 28 20 9976824000 = true := by
  decide +kernel

theorem exactSample_19_28 :
    ramseyMaxGap ((19 : ℕ) : ℝ) 21 (((28 : ℕ) : ℝ)/10) =
      ((9976824000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 19 28 (by decide) 9976824000 8247507840 (by decide) ?_ (by decide +kernel)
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
