import CertificateBounds

private theorem cover_0 : scaledColumnCheck 45 4 0 19787367600 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 45 4 1 19787367600 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 45 4 2 19787367600 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 45 4 3 19787367600 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 45 4 4 19787367600 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 45 4 5 19787367600 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 45 4 6 19787367600 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 45 4 7 19787367600 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 45 4 8 19787367600 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 45 4 9 19787367600 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 45 4 10 19787367600 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 45 4 11 19787367600 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 45 4 12 19787367600 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 45 4 13 19787367600 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 45 4 14 19787367600 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 45 4 15 19787367600 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 45 4 16 19787367600 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 45 4 17 19787367600 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 45 4 18 19787367600 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 45 4 19 19787367600 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 45 4 20 19787367600 = true := by
  decide +kernel

theorem exactSample_45_4 :
    ramseyMaxGap ((45 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ)/10) =
      ((19787367600 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 45 4 (by decide) 19787367600 26305559280 (by decide) ?_ (by decide +kernel)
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
