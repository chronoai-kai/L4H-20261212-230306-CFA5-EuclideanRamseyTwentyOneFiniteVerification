import CertificateBounds

private theorem cover_0 : scaledColumnCheck 53 127 0 30048147360 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 53 127 1 30048147360 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 53 127 2 30048147360 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 53 127 3 30048147360 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 53 127 4 30048147360 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 53 127 5 30048147360 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 53 127 6 30048147360 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 53 127 7 30048147360 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 53 127 8 30048147360 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 53 127 9 30048147360 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 53 127 10 30048147360 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 53 127 11 30048147360 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 53 127 12 30048147360 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 53 127 13 30048147360 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 53 127 14 30048147360 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 53 127 15 30048147360 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 53 127 16 30048147360 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 53 127 17 30048147360 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 53 127 18 30048147360 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 53 127 19 30048147360 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 53 127 20 30048147360 = true := by
  decide +kernel

theorem exactSample_53_127 :
    ramseyMaxGap ((53 : ℕ) : ℝ) 21 (((127 : ℕ) : ℝ)/10) =
      ((30048147360 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 53 127 (by decide) 30048147360 7717968720 (by decide) ?_ (by decide +kernel)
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
