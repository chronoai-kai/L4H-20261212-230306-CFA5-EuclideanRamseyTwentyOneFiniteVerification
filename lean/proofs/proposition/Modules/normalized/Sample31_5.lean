import CertificateBounds

private theorem cover_0 : scaledColumnCheck 31 5 0 16295479200 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 31 5 1 16295479200 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 31 5 2 16295479200 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 31 5 3 16295479200 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 31 5 4 16295479200 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 31 5 5 16295479200 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 31 5 6 16295479200 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 31 5 7 16295479200 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 31 5 8 16295479200 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 31 5 9 16295479200 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 31 5 10 16295479200 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 31 5 11 16295479200 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 31 5 12 16295479200 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 31 5 13 16295479200 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 31 5 14 16295479200 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 31 5 15 16295479200 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 31 5 16 16295479200 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 31 5 17 16295479200 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 31 5 18 16295479200 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 31 5 19 16295479200 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 31 5 20 16295479200 = true := by
  decide +kernel

theorem exactSample_31_5 :
    ramseyMaxGap ((31 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((16295479200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 31 5 (by decide) 16295479200 12803590800 (by decide) ?_ (by decide +kernel)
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
