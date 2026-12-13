import CertificateBounds

private theorem cover_0 : scaledColumnCheck 31 4 0 15247912680 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 31 4 1 15247912680 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 31 4 2 15247912680 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 31 4 3 15247912680 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 31 4 4 15247912680 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 31 4 5 15247912680 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 31 4 6 15247912680 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 31 4 7 15247912680 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 31 4 8 15247912680 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 31 4 9 15247912680 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 31 4 10 15247912680 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 31 4 11 15247912680 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 31 4 12 15247912680 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 31 4 13 15247912680 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 31 4 14 15247912680 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 31 4 15 15247912680 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 31 4 16 15247912680 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 31 4 17 15247912680 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 31 4 18 15247912680 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 31 4 19 15247912680 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 31 4 20 15247912680 = true := by
  decide +kernel

theorem exactSample_31_4 :
    ramseyMaxGap ((31 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ)/10) =
      ((15247912680 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 31 4 (by decide) 15247912680 46674908280 (by decide) ?_ (by decide +kernel)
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
