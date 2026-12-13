import CertificateBounds

private theorem cover_0 : scaledColumnCheck 50 19 0 27935107200 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 50 19 1 27935107200 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 50 19 2 27935107200 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 50 19 3 27935107200 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 50 19 4 27935107200 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 50 19 5 27935107200 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 50 19 6 27935107200 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 50 19 7 27935107200 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 50 19 8 27935107200 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 50 19 9 27935107200 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 50 19 10 27935107200 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 50 19 11 27935107200 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 50 19 12 27935107200 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 50 19 13 27935107200 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 50 19 14 27935107200 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 50 19 15 27935107200 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 50 19 16 27935107200 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 50 19 17 27935107200 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 50 19 18 27935107200 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 50 19 19 27935107200 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 50 19 20 27935107200 = true := by
  decide +kernel

theorem exactSample_50_19 :
    ramseyMaxGap ((50 : ℕ) : ℝ) 21 (((19 : ℕ) : ℝ)/10) =
      ((27935107200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 50 19 (by decide) 27935107200 14665931280 (by decide) ?_ (by decide +kernel)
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
