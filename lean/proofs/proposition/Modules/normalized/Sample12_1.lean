import CertificateBounds

private theorem cover_0 : scaledColumnCheck 12 1 0 5819814000 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 12 1 1 5819814000 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 12 1 2 5819814000 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 12 1 3 5819814000 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 12 1 4 5819814000 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 12 1 5 5819814000 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 12 1 6 5819814000 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 12 1 7 5819814000 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 12 1 8 5819814000 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 12 1 9 5819814000 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 12 1 10 5819814000 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 12 1 11 5819814000 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 12 1 12 5819814000 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 12 1 13 5819814000 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 12 1 14 5819814000 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 12 1 15 5819814000 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 12 1 16 5819814000 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 12 1 17 5819814000 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 12 1 18 5819814000 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 12 1 19 5819814000 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 12 1 20 5819814000 = true := by
  decide +kernel

theorem exactSample_12_1 :
    ramseyMaxGap ((12 : ℕ) : ℝ) 21 (((1 : ℕ) : ℝ)/10) =
      ((5819814000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 12 1 (by decide) 5819814000 7449361920 (by decide) ?_ (by decide +kernel)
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
