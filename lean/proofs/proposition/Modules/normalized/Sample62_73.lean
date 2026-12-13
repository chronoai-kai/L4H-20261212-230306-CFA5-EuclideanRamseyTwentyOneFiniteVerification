import CertificateBounds

private theorem cover_0 : scaledColumnCheck 62 73 0 34453298880 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 62 73 1 34453298880 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 62 73 2 34453298880 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 62 73 3 34453298880 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 62 73 4 34453298880 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 62 73 5 34453298880 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 62 73 6 34453298880 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 62 73 7 34453298880 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 62 73 8 34453298880 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 62 73 9 34453298880 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 62 73 10 34453298880 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 62 73 11 34453298880 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 62 73 12 34453298880 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 62 73 13 34453298880 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 62 73 14 34453298880 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 62 73 15 34453298880 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 62 73 16 34453298880 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 62 73 17 34453298880 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 62 73 18 34453298880 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 62 73 19 34453298880 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 62 73 20 34453298880 = true := by
  decide +kernel

theorem exactSample_62_73 :
    ramseyMaxGap ((62 : ℕ) : ℝ) 21 (((73 : ℕ) : ℝ)/10) =
      ((34453298880 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 62 73 (by decide) 34453298880 8147739600 (by decide) ?_ (by decide +kernel)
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
