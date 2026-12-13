import CertificateBounds

private theorem cover_0 : scaledColumnCheck 25 2 0 12803590800 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 25 2 1 12803590800 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 25 2 2 12803590800 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 25 2 3 12803590800 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 25 2 4 12803590800 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 25 2 5 12803590800 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 25 2 6 12803590800 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 25 2 7 12803590800 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 25 2 8 12803590800 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 25 2 9 12803590800 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 25 2 10 12803590800 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 25 2 11 12803590800 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 25 2 12 12803590800 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 25 2 13 12803590800 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 25 2 14 12803590800 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 25 2 15 12803590800 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 25 2 16 12803590800 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 25 2 17 12803590800 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 25 2 18 12803590800 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 25 2 19 12803590800 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 25 2 20 12803590800 = true := by
  decide +kernel

theorem exactSample_25_2 :
    ramseyMaxGap ((25 : ℕ) : ℝ) 21 (((2 : ℕ) : ℝ)/10) =
      ((12803590800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 25 2 (by decide) 12803590800 19787367600 (by decide) ?_ (by decide +kernel)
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
