import CertificateBounds

private theorem cover_0 : scaledColumnCheck 13 21 0 6518191680 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 13 21 1 6518191680 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 13 21 2 6518191680 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 13 21 3 6518191680 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 13 21 4 6518191680 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 13 21 5 6518191680 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 13 21 6 6518191680 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 13 21 7 6518191680 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 13 21 8 6518191680 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 13 21 9 6518191680 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 13 21 10 6518191680 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 13 21 11 6518191680 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 13 21 12 6518191680 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 13 21 13 6518191680 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 13 21 14 6518191680 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 13 21 15 6518191680 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 13 21 16 6518191680 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 13 21 17 6518191680 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 13 21 18 6518191680 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 13 21 19 6518191680 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 13 21 20 6518191680 = true := by
  decide +kernel

theorem exactSample_13_21 :
    ramseyMaxGap ((13 : ℕ) : ℝ) 21 (((21 : ℕ) : ℝ)/10) =
      ((6518191680 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 13 21 (by decide) 6518191680 7682154480 (by decide) ?_ (by decide +kernel)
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
