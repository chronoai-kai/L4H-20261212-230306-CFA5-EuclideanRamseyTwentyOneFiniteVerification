import CertificateBounds

private theorem cover_0 : scaledColumnCheck 47 5 0 25607181600 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 47 5 1 25607181600 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 47 5 2 25607181600 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 47 5 3 25607181600 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 47 5 4 25607181600 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 47 5 5 25607181600 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 47 5 6 25607181600 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 47 5 7 25607181600 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 47 5 8 25607181600 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 47 5 9 25607181600 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 47 5 10 25607181600 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 47 5 11 25607181600 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 47 5 12 25607181600 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 47 5 13 25607181600 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 47 5 14 25607181600 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 47 5 15 25607181600 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 47 5 16 25607181600 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 47 5 17 25607181600 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 47 5 18 25607181600 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 47 5 19 25607181600 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 47 5 20 25607181600 = true := by
  decide +kernel

theorem exactSample_47_5 :
    ramseyMaxGap ((47 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((25607181600 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 47 5 (by decide) 25607181600 31426995600 (by decide) ?_ (by decide +kernel)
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
