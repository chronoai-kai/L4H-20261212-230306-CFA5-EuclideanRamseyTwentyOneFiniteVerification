import CertificateBounds

private theorem cover_0 : scaledColumnCheck 56 83 0 29331862560 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 56 83 1 29331862560 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 56 83 2 29331862560 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 56 83 3 29331862560 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 56 83 4 29331862560 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 56 83 5 29331862560 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 56 83 6 29331862560 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 56 83 7 29331862560 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 56 83 8 29331862560 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 56 83 9 29331862560 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 56 83 10 29331862560 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 56 83 11 29331862560 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 56 83 12 29331862560 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 56 83 13 29331862560 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 56 83 14 29331862560 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 56 83 15 29331862560 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 56 83 16 29331862560 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 56 83 17 29331862560 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 56 83 18 29331862560 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 56 83 19 29331862560 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 56 83 20 29331862560 = true := by
  decide +kernel

theorem exactSample_56_83 :
    ramseyMaxGap ((56 : ℕ) : ℝ) 21 (((83 : ℕ) : ℝ)/10) =
      ((29331862560 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 56 83 (by decide) 29331862560 23977633680 (by decide) ?_ (by decide +kernel)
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
