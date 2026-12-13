import CertificateBounds

private theorem cover_0 : scaledColumnCheck 17 3 0 8328800480 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 17 3 1 8328800480 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 17 3 2 8328800480 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 17 3 3 8328800480 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 17 3 4 8328800480 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 17 3 5 8328800480 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 17 3 6 8328800480 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 17 3 7 8328800480 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 17 3 8 8328800480 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 17 3 9 8328800480 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 17 3 10 8328800480 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 17 3 11 8328800480 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 17 3 12 8328800480 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 17 3 13 8328800480 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 17 3 14 8328800480 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 17 3 15 8328800480 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 17 3 16 8328800480 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 17 3 17 8328800480 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 17 3 18 8328800480 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 17 3 19 8328800480 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 17 3 20 8328800480 = true := by
  decide +kernel

theorem exactSample_17_3 :
    ramseyMaxGap ((17 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ)/10) =
      ((8328800480 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 17 3 (by decide) 8328800480 23408585200 (by decide) ?_ (by decide +kernel)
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
