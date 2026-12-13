import CertificateBounds

private theorem cover_0 : scaledColumnCheck 11 1 0 4988412000 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 11 1 1 4988412000 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 11 1 2 4988412000 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 11 1 3 4988412000 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 11 1 4 4988412000 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 11 1 5 4988412000 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 11 1 6 4988412000 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 11 1 7 4988412000 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 11 1 8 4988412000 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 11 1 9 4988412000 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 11 1 10 4988412000 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 11 1 11 4988412000 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 11 1 12 4988412000 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 11 1 13 4988412000 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 11 1 14 4988412000 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 11 1 15 4988412000 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 11 1 16 4988412000 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 11 1 17 4988412000 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 11 1 18 4988412000 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 11 1 19 4988412000 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 11 1 20 4988412000 = true := by
  decide +kernel

theorem exactSample_11_1 :
    ramseyMaxGap ((11 : ℕ) : ℝ) 21 (((1 : ℕ) : ℝ)/10) =
      ((4988412000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 11 1 (by decide) 4988412000 3558400560 (by decide) ?_ (by decide +kernel)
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
