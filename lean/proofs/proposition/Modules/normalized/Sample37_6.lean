import CertificateBounds

private theorem cover_0 : scaledColumnCheck 37 6 0 19088989920 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 37 6 1 19088989920 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 37 6 2 19088989920 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 37 6 3 19088989920 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 37 6 4 19088989920 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 37 6 5 19088989920 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 37 6 6 19088989920 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 37 6 7 19088989920 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 37 6 8 19088989920 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 37 6 9 19088989920 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 37 6 10 19088989920 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 37 6 11 19088989920 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 37 6 12 19088989920 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 37 6 13 19088989920 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 37 6 14 19088989920 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 37 6 15 19088989920 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 37 6 16 19088989920 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 37 6 17 19088989920 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 37 6 18 19088989920 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 37 6 19 19088989920 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 37 6 20 19088989920 = true := by
  decide +kernel

theorem exactSample_37_6 :
    ramseyMaxGap ((37 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ)/10) =
      ((19088989920 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 37 6 (by decide) 19088989920 15131516400 (by decide) ?_ (by decide +kernel)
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
