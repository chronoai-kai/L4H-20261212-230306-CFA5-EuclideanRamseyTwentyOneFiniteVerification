import CertificateBounds

private theorem cover_0 : scaledColumnCheck 47 9 0 25278533280 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 47 9 1 25278533280 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 47 9 2 25278533280 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 47 9 3 25278533280 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 47 9 4 25278533280 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 47 9 5 25278533280 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 47 9 6 25278533280 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 47 9 7 25278533280 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 47 9 8 25278533280 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 47 9 9 25278533280 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 47 9 10 25278533280 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 47 9 11 25278533280 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 47 9 12 25278533280 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 47 9 13 25278533280 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 47 9 14 25278533280 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 47 9 15 25278533280 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 47 9 16 25278533280 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 47 9 17 25278533280 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 47 9 18 25278533280 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 47 9 19 25278533280 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 47 9 20 25278533280 = true := by
  decide +kernel

theorem exactSample_47_9 :
    ramseyMaxGap ((47 : ℕ) : ℝ) 21 (((9 : ℕ) : ℝ)/10) =
      ((25278533280 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 47 9 (by decide) 25278533280 63168945840 (by decide) ?_ (by decide +kernel)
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
