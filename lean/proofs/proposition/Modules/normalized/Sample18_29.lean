import CertificateBounds

private theorem cover_0 : scaledColumnCheck 18 29 0 9311702400 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 18 29 1 9311702400 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 18 29 2 9311702400 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 18 29 3 9311702400 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 18 29 4 9311702400 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 18 29 5 9311702400 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 18 29 6 9311702400 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 18 29 7 9311702400 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 18 29 8 9311702400 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 18 29 9 9311702400 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 18 29 10 9311702400 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 18 29 11 9311702400 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 18 29 12 9311702400 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 18 29 13 9311702400 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 18 29 14 9311702400 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 18 29 15 9311702400 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 18 29 16 9311702400 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 18 29 17 9311702400 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 18 29 18 9311702400 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 18 29 19 9311702400 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 18 29 20 9311702400 = true := by
  decide +kernel

theorem exactSample_18_29 :
    ramseyMaxGap ((18 : ℕ) : ℝ) 21 (((29 : ℕ) : ℝ)/10) =
      ((9311702400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 18 29 (by decide) 9311702400 11174042880 (by decide) ?_ (by decide +kernel)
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
