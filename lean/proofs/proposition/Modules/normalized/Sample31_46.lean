import CertificateBounds

private theorem cover_0 : scaledColumnCheck 31 46 0 16761064320 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 31 46 1 16761064320 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 31 46 2 16761064320 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 31 46 3 16761064320 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 31 46 4 16761064320 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 31 46 5 16761064320 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 31 46 6 16761064320 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 31 46 7 16761064320 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 31 46 8 16761064320 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 31 46 9 16761064320 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 31 46 10 16761064320 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 31 46 11 16761064320 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 31 46 12 16761064320 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 31 46 13 16761064320 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 31 46 14 16761064320 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 31 46 15 16761064320 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 31 46 16 16761064320 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 31 46 17 16761064320 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 31 46 18 16761064320 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 31 46 19 16761064320 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 31 46 20 16761064320 = true := by
  decide +kernel

theorem exactSample_31_46 :
    ramseyMaxGap ((31 : ℕ) : ℝ) 21 (((46 : ℕ) : ℝ)/10) =
      ((16761064320 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 31 46 (by decide) 16761064320 13036383360 (by decide) ?_ (by decide +kernel)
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
