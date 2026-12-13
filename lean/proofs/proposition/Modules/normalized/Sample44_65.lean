import CertificateBounds

private theorem cover_0 : scaledColumnCheck 44 65 0 21450171600 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 44 65 1 21450171600 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 44 65 2 21450171600 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 44 65 3 21450171600 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 44 65 4 21450171600 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 44 65 5 21450171600 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 44 65 6 21450171600 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 44 65 7 21450171600 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 44 65 8 21450171600 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 44 65 9 21450171600 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 44 65 10 21450171600 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 44 65 11 21450171600 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 44 65 12 21450171600 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 44 65 13 21450171600 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 44 65 14 21450171600 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 44 65 15 21450171600 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 44 65 16 21450171600 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 44 65 17 21450171600 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 44 65 18 21450171600 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 44 65 19 21450171600 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 44 65 20 21450171600 = true := by
  decide +kernel

theorem exactSample_44_65 :
    ramseyMaxGap ((44 : ℕ) : ℝ) 21 (((65 : ℕ) : ℝ)/10) =
      ((21450171600 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 44 65 (by decide) 21450171600 18290844000 (by decide) ?_ (by decide +kernel)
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
