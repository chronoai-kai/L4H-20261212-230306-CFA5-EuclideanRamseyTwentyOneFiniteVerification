import CertificateBounds

private theorem cover_0 : scaledColumnCheck 65 157 0 34453298880 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 65 157 1 34453298880 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 65 157 2 34453298880 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 65 157 3 34453298880 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 65 157 4 34453298880 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 65 157 5 34453298880 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 65 157 6 34453298880 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 65 157 7 34453298880 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 65 157 8 34453298880 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 65 157 9 34453298880 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 65 157 10 34453298880 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 65 157 11 34453298880 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 65 157 12 34453298880 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 65 157 13 34453298880 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 65 157 14 34453298880 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 65 157 15 34453298880 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 65 157 16 34453298880 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 65 157 17 34453298880 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 65 157 18 34453298880 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 65 157 19 34453298880 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 65 157 20 34453298880 = true := by
  decide +kernel

theorem exactSample_65_157 :
    ramseyMaxGap ((65 : ℕ) : ℝ) 21 (((157 : ℕ) : ℝ)/10) =
      ((34453298880 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 65 157 (by decide) 34453298880 93815401680 (by decide) ?_ (by decide +kernel)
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
