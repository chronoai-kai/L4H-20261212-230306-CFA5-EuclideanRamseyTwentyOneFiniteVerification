import CertificateBounds

private theorem cover_0 : scaledColumnCheck 59 5 0 27935107200 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 59 5 1 27935107200 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 59 5 2 27935107200 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 59 5 3 27935107200 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 59 5 4 27935107200 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 59 5 5 27935107200 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 59 5 6 27935107200 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 59 5 7 27935107200 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 59 5 8 27935107200 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 59 5 9 27935107200 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 59 5 10 27935107200 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 59 5 11 27935107200 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 59 5 12 27935107200 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 59 5 13 27935107200 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 59 5 14 27935107200 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 59 5 15 27935107200 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 59 5 16 27935107200 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 59 5 17 27935107200 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 59 5 18 27935107200 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 59 5 19 27935107200 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 59 5 20 27935107200 = true := by
  decide +kernel

theorem exactSample_59_5 :
    ramseyMaxGap ((59 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((27935107200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 59 5 (by decide) 27935107200 36082846800 (by decide) ?_ (by decide +kernel)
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
