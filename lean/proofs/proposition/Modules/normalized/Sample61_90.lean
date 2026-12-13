import CertificateBounds

private theorem cover_0 : scaledColumnCheck 61 90 0 30928154400 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 61 90 1 30928154400 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 61 90 2 30928154400 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 61 90 3 30928154400 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 61 90 4 30928154400 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 61 90 5 30928154400 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 61 90 6 30928154400 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 61 90 7 30928154400 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 61 90 8 30928154400 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 61 90 9 30928154400 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 61 90 10 30928154400 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 61 90 11 30928154400 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 61 90 12 30928154400 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 61 90 13 30928154400 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 61 90 14 30928154400 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 61 90 15 30928154400 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 61 90 16 30928154400 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 61 90 17 30928154400 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 61 90 18 30928154400 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 61 90 19 30928154400 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 61 90 20 30928154400 = true := by
  decide +kernel

theorem exactSample_61_90 :
    ramseyMaxGap ((61 : ℕ) : ℝ) 21 (((90 : ℕ) : ℝ)/10) =
      ((30928154400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 61 90 (by decide) 30928154400 25939742400 (by decide) ?_ (by decide +kernel)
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
