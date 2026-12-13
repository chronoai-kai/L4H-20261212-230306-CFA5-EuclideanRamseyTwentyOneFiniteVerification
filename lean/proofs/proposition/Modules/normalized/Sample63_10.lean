import CertificateBounds

private theorem cover_0 : scaledColumnCheck 63 10 0 34918884000 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 63 10 1 34918884000 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 63 10 2 34918884000 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 63 10 3 34918884000 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 63 10 4 34918884000 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 63 10 5 34918884000 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 63 10 6 34918884000 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 63 10 7 34918884000 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 63 10 8 34918884000 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 63 10 9 34918884000 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 63 10 10 34918884000 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 63 10 11 34918884000 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 63 10 12 34918884000 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 63 10 13 34918884000 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 63 10 14 34918884000 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 63 10 15 34918884000 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 63 10 16 34918884000 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 63 10 17 34918884000 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 63 10 18 34918884000 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 63 10 19 34918884000 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 63 10 20 34918884000 = true := by
  decide +kernel

theorem exactSample_63_10 :
    ramseyMaxGap ((63 : ℕ) : ℝ) 21 (((10 : ℕ) : ℝ)/10) =
      ((34918884000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 63 10 (by decide) 34918884000 26771144400 (by decide) ?_ (by decide +kernel)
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
