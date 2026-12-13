import CertificateBounds

private theorem cover_0 : scaledColumnCheck 50 7 0 25451986560 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 50 7 1 25451986560 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 50 7 2 25451986560 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 50 7 3 25451986560 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 50 7 4 25451986560 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 50 7 5 25451986560 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 50 7 6 25451986560 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 50 7 7 25451986560 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 50 7 8 25451986560 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 50 7 9 25451986560 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 50 7 10 25451986560 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 50 7 11 25451986560 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 50 7 12 25451986560 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 50 7 13 25451986560 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 50 7 14 25451986560 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 50 7 15 25451986560 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 50 7 16 25451986560 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 50 7 17 25451986560 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 50 7 18 25451986560 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 50 7 19 25451986560 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 50 7 20 25451986560 = true := by
  decide +kernel

theorem exactSample_50_7 :
    ramseyMaxGap ((50 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((25451986560 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 50 7 (by decide) 25451986560 15907491600 (by decide) ?_ (by decide +kernel)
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
