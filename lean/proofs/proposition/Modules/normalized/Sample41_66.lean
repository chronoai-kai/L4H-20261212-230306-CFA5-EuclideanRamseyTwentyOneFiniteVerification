import CertificateBounds

private theorem cover_0 : scaledColumnCheck 41 66 0 21416915520 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 41 66 1 21416915520 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 41 66 2 21416915520 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 41 66 3 21416915520 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 41 66 4 21416915520 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 41 66 5 21416915520 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 41 66 6 21416915520 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 41 66 7 21416915520 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 41 66 8 21416915520 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 41 66 9 21416915520 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 41 66 10 21416915520 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 41 66 11 21416915520 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 41 66 12 21416915520 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 41 66 13 21416915520 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 41 66 14 21416915520 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 41 66 15 21416915520 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 41 66 16 21416915520 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 41 66 17 21416915520 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 41 66 18 21416915520 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 41 66 19 21416915520 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 41 66 20 21416915520 = true := by
  decide +kernel

theorem exactSample_41_66 :
    ramseyMaxGap ((41 : ℕ) : ℝ) 21 (((66 : ℕ) : ℝ)/10) =
      ((21416915520 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 41 66 (by decide) 21416915520 56568592080 (by decide) ?_ (by decide +kernel)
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
