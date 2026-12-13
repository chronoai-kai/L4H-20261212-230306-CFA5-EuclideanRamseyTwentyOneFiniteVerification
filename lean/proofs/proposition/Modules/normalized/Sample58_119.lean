import CertificateBounds

private theorem cover_0 : scaledColumnCheck 58 119 0 31349398080 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 58 119 1 31349398080 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 58 119 2 31349398080 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 58 119 3 31349398080 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 58 119 4 31349398080 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 58 119 5 31349398080 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 58 119 6 31349398080 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 58 119 7 31349398080 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 58 119 8 31349398080 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 58 119 9 31349398080 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 58 119 10 31349398080 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 58 119 11 31349398080 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 58 119 12 31349398080 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 58 119 13 31349398080 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 58 119 14 31349398080 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 58 119 15 31349398080 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 58 119 16 31349398080 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 58 119 17 31349398080 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 58 119 18 31349398080 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 58 119 19 31349398080 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 58 119 20 31349398080 = true := by
  decide +kernel

theorem exactSample_58_119 :
    ramseyMaxGap ((58 : ℕ) : ℝ) 21 (((119 : ℕ) : ℝ)/10) =
      ((31349398080 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 58 119 (by decide) 31349398080 6828581760 (by decide) ?_ (by decide +kernel)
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
