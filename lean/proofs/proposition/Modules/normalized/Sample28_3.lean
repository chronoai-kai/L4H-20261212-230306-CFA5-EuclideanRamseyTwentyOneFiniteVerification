import CertificateBounds

private theorem cover_0 : scaledColumnCheck 28 3 0 15131516400 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 28 3 1 15131516400 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 28 3 2 15131516400 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 28 3 3 15131516400 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 28 3 4 15131516400 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 28 3 5 15131516400 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 28 3 6 15131516400 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 28 3 7 15131516400 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 28 3 8 15131516400 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 28 3 9 15131516400 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 28 3 10 15131516400 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 28 3 11 15131516400 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 28 3 12 15131516400 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 28 3 13 15131516400 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 28 3 14 15131516400 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 28 3 15 15131516400 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 28 3 16 15131516400 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 28 3 17 15131516400 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 28 3 18 15131516400 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 28 3 19 15131516400 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 28 3 20 15131516400 = true := by
  decide +kernel

theorem exactSample_28_3 :
    ramseyMaxGap ((28 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ)/10) =
      ((15131516400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 28 3 (by decide) 15131516400 18623404800 (by decide) ?_ (by decide +kernel)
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
