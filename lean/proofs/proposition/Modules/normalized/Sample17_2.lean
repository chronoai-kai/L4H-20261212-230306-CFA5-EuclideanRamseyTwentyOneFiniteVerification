import CertificateBounds

private theorem cover_0 : scaledColumnCheck 17 2 0 9311702400 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 17 2 1 9311702400 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 17 2 2 9311702400 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 17 2 3 9311702400 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 17 2 4 9311702400 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 17 2 5 9311702400 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 17 2 6 9311702400 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 17 2 7 9311702400 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 17 2 8 9311702400 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 17 2 9 9311702400 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 17 2 10 9311702400 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 17 2 11 9311702400 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 17 2 12 9311702400 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 17 2 13 9311702400 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 17 2 14 9311702400 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 17 2 15 9311702400 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 17 2 16 9311702400 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 17 2 17 9311702400 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 17 2 18 9311702400 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 17 2 19 9311702400 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 17 2 20 9311702400 = true := by
  decide +kernel

theorem exactSample_17_2 :
    ramseyMaxGap ((17 : ℕ) : ℝ) 21 (((2 : ℕ) : ℝ)/10) =
      ((9311702400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 17 2 (by decide) 9311702400 7682154480 (by decide) ?_ (by decide +kernel)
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
