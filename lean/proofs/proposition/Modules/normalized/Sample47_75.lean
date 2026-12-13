import CertificateBounds

private theorem cover_0 : scaledColumnCheck 47 75 0 24831206400 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 47 75 1 24831206400 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 47 75 2 24831206400 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 47 75 3 24831206400 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 47 75 4 24831206400 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 47 75 5 24831206400 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 47 75 6 24831206400 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 47 75 7 24831206400 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 47 75 8 24831206400 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 47 75 9 24831206400 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 47 75 10 24831206400 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 47 75 11 24831206400 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 47 75 12 24831206400 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 47 75 13 24831206400 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 47 75 14 24831206400 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 47 75 15 24831206400 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 47 75 16 24831206400 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 47 75 17 24831206400 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 47 75 18 24831206400 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 47 75 19 24831206400 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 47 75 20 24831206400 = true := by
  decide +kernel

theorem exactSample_47_75 :
    ramseyMaxGap ((47 : ℕ) : ℝ) 21 (((75 : ℕ) : ℝ)/10) =
      ((24831206400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 47 75 (by decide) 24831206400 3297894600 (by decide) ?_ (by decide +kernel)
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
