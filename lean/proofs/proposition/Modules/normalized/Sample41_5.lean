import CertificateBounds

private theorem cover_0 : scaledColumnCheck 41 5 0 21616452000 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 41 5 1 21616452000 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 41 5 2 21616452000 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 41 5 3 21616452000 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 41 5 4 21616452000 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 41 5 5 21616452000 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 41 5 6 21616452000 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 41 5 7 21616452000 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 41 5 8 21616452000 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 41 5 9 21616452000 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 41 5 10 21616452000 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 41 5 11 21616452000 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 41 5 12 21616452000 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 41 5 13 21616452000 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 41 5 14 21616452000 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 41 5 15 21616452000 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 41 5 16 21616452000 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 41 5 17 21616452000 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 41 5 18 21616452000 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 41 5 19 21616452000 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 41 5 20 21616452000 = true := by
  decide +kernel

theorem exactSample_41_5 :
    ramseyMaxGap ((41 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((21616452000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 41 5 (by decide) 21616452000 17625722400 (by decide) ?_ (by decide +kernel)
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
