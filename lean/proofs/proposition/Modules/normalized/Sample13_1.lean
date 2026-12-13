import CertificateBounds

private theorem cover_0 : scaledColumnCheck 13 1 0 6983776800 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 13 1 1 6983776800 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 13 1 2 6983776800 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 13 1 3 6983776800 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 13 1 4 6983776800 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 13 1 5 6983776800 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 13 1 6 6983776800 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 13 1 7 6983776800 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 13 1 8 6983776800 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 13 1 9 6983776800 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 13 1 10 6983776800 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 13 1 11 6983776800 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 13 1 12 6983776800 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 13 1 13 6983776800 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 13 1 14 6983776800 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 13 1 15 6983776800 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 13 1 16 6983776800 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 13 1 17 6983776800 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 13 1 18 6983776800 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 13 1 19 6983776800 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 13 1 20 6983776800 = true := by
  decide +kernel

theorem exactSample_13_1 :
    ramseyMaxGap ((13 : ℕ) : ℝ) 21 (((1 : ℕ) : ℝ)/10) =
      ((6983776800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 13 1 (by decide) 6983776800 25607181600 (by decide) ?_ (by decide +kernel)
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
