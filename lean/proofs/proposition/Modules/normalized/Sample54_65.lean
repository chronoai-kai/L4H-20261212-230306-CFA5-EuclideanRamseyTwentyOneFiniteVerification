import CertificateBounds

private theorem cover_0 : scaledColumnCheck 54 65 0 28433948400 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 54 65 1 28433948400 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 54 65 2 28433948400 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 54 65 3 28433948400 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 54 65 4 28433948400 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 54 65 5 28433948400 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 54 65 6 28433948400 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 54 65 7 28433948400 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 54 65 8 28433948400 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 54 65 9 28433948400 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 54 65 10 28433948400 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 54 65 11 28433948400 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 54 65 12 28433948400 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 54 65 13 28433948400 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 54 65 14 28433948400 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 54 65 15 28433948400 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 54 65 16 28433948400 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 54 65 17 28433948400 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 54 65 18 28433948400 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 54 65 19 28433948400 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 54 65 20 28433948400 = true := by
  decide +kernel

theorem exactSample_54_65 :
    ramseyMaxGap ((54 : ℕ) : ℝ) 21 (((65 : ℕ) : ℝ)/10) =
      ((28433948400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 54 65 (by decide) 28433948400 4988412000 (by decide) ?_ (by decide +kernel)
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
