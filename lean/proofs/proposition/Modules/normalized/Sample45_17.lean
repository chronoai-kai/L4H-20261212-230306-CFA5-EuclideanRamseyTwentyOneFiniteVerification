import CertificateBounds

private theorem cover_0 : scaledColumnCheck 45 17 0 25607181600 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 45 17 1 25607181600 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 45 17 2 25607181600 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 45 17 3 25607181600 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 45 17 4 25607181600 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 45 17 5 25607181600 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 45 17 6 25607181600 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 45 17 7 25607181600 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 45 17 8 25607181600 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 45 17 9 25607181600 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 45 17 10 25607181600 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 45 17 11 25607181600 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 45 17 12 25607181600 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 45 17 13 25607181600 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 45 17 14 25607181600 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 45 17 15 25607181600 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 45 17 16 25607181600 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 45 17 17 25607181600 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 45 17 18 25607181600 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 45 17 19 25607181600 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 45 17 20 25607181600 = true := by
  decide +kernel

theorem exactSample_45_17 :
    ramseyMaxGap ((45 : ℕ) : ℝ) 21 (((17 : ℕ) : ℝ)/10) =
      ((25607181600 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 45 17 (by decide) 25607181600 21649708080 (by decide) ?_ (by decide +kernel)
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
