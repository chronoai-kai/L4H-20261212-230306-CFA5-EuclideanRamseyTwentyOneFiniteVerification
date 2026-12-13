import CertificateBounds

private theorem cover_0 : scaledColumnCheck 57 10 0 27159132000 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 57 10 1 27159132000 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 57 10 2 27159132000 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 57 10 3 27159132000 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 57 10 4 27159132000 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 57 10 5 27159132000 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 57 10 6 27159132000 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 57 10 7 27159132000 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 57 10 8 27159132000 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 57 10 9 27159132000 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 57 10 10 27159132000 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 57 10 11 27159132000 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 57 10 12 27159132000 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 57 10 13 27159132000 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 57 10 14 27159132000 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 57 10 15 27159132000 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 57 10 16 27159132000 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 57 10 17 27159132000 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 57 10 18 27159132000 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 57 10 19 27159132000 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 57 10 20 27159132000 = true := by
  decide +kernel

theorem exactSample_57_10 :
    ramseyMaxGap ((57 : ℕ) : ℝ) 21 (((10 : ℕ) : ℝ)/10) =
      ((27159132000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 57 10 (by decide) 27159132000 78761482800 (by decide) ?_ (by decide +kernel)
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
