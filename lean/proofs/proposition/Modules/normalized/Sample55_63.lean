import CertificateBounds

private theorem cover_0 : scaledColumnCheck 55 63 0 29664423360 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 55 63 1 29664423360 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 55 63 2 29664423360 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 55 63 3 29664423360 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 55 63 4 29664423360 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 55 63 5 29664423360 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 55 63 6 29664423360 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 55 63 7 29664423360 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 55 63 8 29664423360 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 55 63 9 29664423360 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 55 63 10 29664423360 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 55 63 11 29664423360 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 55 63 12 29664423360 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 55 63 13 29664423360 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 55 63 14 29664423360 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 55 63 15 29664423360 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 55 63 16 29664423360 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 55 63 17 29664423360 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 55 63 18 29664423360 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 55 63 19 29664423360 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 55 63 20 29664423360 = true := by
  decide +kernel

theorem exactSample_55_63 :
    ramseyMaxGap ((55 : ℕ) : ℝ) 21 (((63 : ℕ) : ℝ)/10) =
      ((29664423360 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 55 63 (by decide) 29664423360 79581799440 (by decide) ?_ (by decide +kernel)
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
