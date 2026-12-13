import CertificateBounds

private theorem cover_0 : scaledColumnCheck 59 87 0 30429313200 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 59 87 1 30429313200 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 59 87 2 30429313200 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 59 87 3 30429313200 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 59 87 4 30429313200 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 59 87 5 30429313200 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 59 87 6 30429313200 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 59 87 7 30429313200 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 59 87 8 30429313200 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 59 87 9 30429313200 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 59 87 10 30429313200 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 59 87 11 30429313200 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 59 87 12 30429313200 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 59 87 13 30429313200 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 59 87 14 30429313200 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 59 87 15 30429313200 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 59 87 16 30429313200 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 59 87 17 30429313200 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 59 87 18 30429313200 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 59 87 19 30429313200 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 59 87 20 30429313200 = true := by
  decide +kernel

theorem exactSample_59_87 :
    ramseyMaxGap ((59 : ℕ) : ℝ) 21 (((87 : ℕ) : ℝ)/10) =
      ((30429313200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 59 87 (by decide) 30429313200 25341132960 (by decide) ?_ (by decide +kernel)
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
