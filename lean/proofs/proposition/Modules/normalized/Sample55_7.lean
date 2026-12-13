import CertificateBounds

private theorem cover_0 : scaledColumnCheck 55 7 0 27120333240 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 55 7 1 27120333240 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 55 7 2 27120333240 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 55 7 3 27120333240 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 55 7 4 27120333240 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 55 7 5 27120333240 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 55 7 6 27120333240 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 55 7 7 27120333240 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 55 7 8 27120333240 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 55 7 9 27120333240 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 55 7 10 27120333240 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 55 7 11 27120333240 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 55 7 12 27120333240 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 55 7 13 27120333240 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 55 7 14 27120333240 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 55 7 15 27120333240 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 55 7 16 27120333240 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 55 7 17 27120333240 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 55 7 18 27120333240 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 55 7 19 27120333240 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 55 7 20 27120333240 = true := by
  decide +kernel

theorem exactSample_55_7 :
    ramseyMaxGap ((55 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((27120333240 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 55 7 (by decide) 27120333240 82990547640 (by decide) ?_ (by decide +kernel)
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
