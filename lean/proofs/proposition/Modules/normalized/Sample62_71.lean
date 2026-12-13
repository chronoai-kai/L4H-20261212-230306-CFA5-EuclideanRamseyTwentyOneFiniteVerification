import CertificateBounds

private theorem cover_0 : scaledColumnCheck 62 71 0 33389104320 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 62 71 1 33389104320 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 62 71 2 33389104320 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 62 71 3 33389104320 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 62 71 4 33389104320 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 62 71 5 33389104320 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 62 71 6 33389104320 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 62 71 7 33389104320 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 62 71 8 33389104320 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 62 71 9 33389104320 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 62 71 10 33389104320 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 62 71 11 33389104320 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 62 71 12 33389104320 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 62 71 13 33389104320 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 62 71 14 33389104320 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 62 71 15 33389104320 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 62 71 16 33389104320 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 62 71 17 33389104320 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 62 71 18 33389104320 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 62 71 19 33389104320 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 62 71 20 33389104320 = true := by
  decide +kernel

theorem exactSample_62_71 :
    ramseyMaxGap ((62 : ℕ) : ℝ) 21 (((71 : ℕ) : ℝ)/10) =
      ((33389104320 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 62 71 (by decide) 33389104320 89824672080 (by decide) ?_ (by decide +kernel)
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
