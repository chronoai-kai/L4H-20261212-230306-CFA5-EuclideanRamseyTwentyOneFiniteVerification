import CertificateBounds

private theorem cover_0 : scaledColumnCheck 9 1 0 4655851200 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 9 1 1 4655851200 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 9 1 2 4655851200 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 9 1 3 4655851200 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 9 1 4 4655851200 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 9 1 5 4655851200 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 9 1 6 4655851200 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 9 1 7 4655851200 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 9 1 8 4655851200 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 9 1 9 4655851200 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 9 1 10 4655851200 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 9 1 11 4655851200 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 9 1 12 4655851200 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 9 1 13 4655851200 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 9 1 14 4655851200 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 9 1 15 4655851200 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 9 1 16 4655851200 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 9 1 17 4655851200 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 9 1 18 4655851200 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 9 1 19 4655851200 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 9 1 20 4655851200 = true := by
  decide +kernel

theorem exactSample_9_1 :
    ramseyMaxGap ((9 : ℕ) : ℝ) 21 (((1 : ℕ) : ℝ)/10) =
      ((4655851200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 9 1 (by decide) 4655851200 4888643760 (by decide) ?_ (by decide +kernel)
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
