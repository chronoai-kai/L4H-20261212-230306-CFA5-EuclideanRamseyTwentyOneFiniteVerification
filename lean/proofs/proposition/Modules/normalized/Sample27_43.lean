import CertificateBounds

private theorem cover_0 : scaledColumnCheck 27 43 0 15131516400 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 27 43 1 15131516400 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 27 43 2 15131516400 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 27 43 3 15131516400 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 27 43 4 15131516400 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 27 43 5 15131516400 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 27 43 6 15131516400 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 27 43 7 15131516400 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 27 43 8 15131516400 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 27 43 9 15131516400 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 27 43 10 15131516400 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 27 43 11 15131516400 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 27 43 12 15131516400 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 27 43 13 15131516400 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 27 43 14 15131516400 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 27 43 15 15131516400 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 27 43 16 15131516400 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 27 43 17 15131516400 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 27 43 18 15131516400 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 27 43 19 15131516400 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 27 43 20 15131516400 = true := by
  decide +kernel

theorem exactSample_27_43 :
    ramseyMaxGap ((27 : ℕ) : ℝ) 21 (((43 : ℕ) : ℝ)/10) =
      ((15131516400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 27 43 (by decide) 15131516400 51214363200 (by decide) ?_ (by decide +kernel)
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
