import CertificateBounds

private theorem cover_0 : scaledColumnCheck 57 65 0 31426995600 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 57 65 1 31426995600 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 57 65 2 31426995600 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 57 65 3 31426995600 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 57 65 4 31426995600 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 57 65 5 31426995600 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 57 65 6 31426995600 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 57 65 7 31426995600 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 57 65 8 31426995600 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 57 65 9 31426995600 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 57 65 10 31426995600 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 57 65 11 31426995600 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 57 65 12 31426995600 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 57 65 13 31426995600 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 57 65 14 31426995600 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 57 65 15 31426995600 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 57 65 16 31426995600 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 57 65 17 31426995600 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 57 65 18 31426995600 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 57 65 19 31426995600 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 57 65 20 31426995600 = true := by
  decide +kernel

theorem exactSample_57_65 :
    ramseyMaxGap ((57 : ℕ) : ℝ) 21 (((65 : ℕ) : ℝ)/10) =
      ((31426995600 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 57 65 (by decide) 31426995600 95444949600 (by decide) ?_ (by decide +kernel)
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
