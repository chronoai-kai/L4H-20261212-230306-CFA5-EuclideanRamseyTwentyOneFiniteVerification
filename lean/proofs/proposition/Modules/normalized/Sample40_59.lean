import CertificateBounds

private theorem cover_0 : scaledColumnCheck 40 59 0 20452489200 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 40 59 1 20452489200 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 40 59 2 20452489200 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 40 59 3 20452489200 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 40 59 4 20452489200 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 40 59 5 20452489200 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 40 59 6 20452489200 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 40 59 7 20452489200 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 40 59 8 20452489200 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 40 59 9 20452489200 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 40 59 10 20452489200 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 40 59 11 20452489200 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 40 59 12 20452489200 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 40 59 13 20452489200 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 40 59 14 20452489200 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 40 59 15 20452489200 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 40 59 16 20452489200 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 40 59 17 20452489200 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 40 59 18 20452489200 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 40 59 19 20452489200 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 40 59 20 20452489200 = true := by
  decide +kernel

theorem exactSample_40_59 :
    ramseyMaxGap ((40 : ℕ) : ℝ) 21 (((59 : ℕ) : ℝ)/10) =
      ((20452489200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 40 59 (by decide) 20452489200 17093625120 (by decide) ?_ (by decide +kernel)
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
