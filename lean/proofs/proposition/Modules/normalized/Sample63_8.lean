import CertificateBounds

private theorem cover_0 : scaledColumnCheck 63 8 0 31077806760 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 63 8 1 31077806760 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 63 8 2 31077806760 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 63 8 3 31077806760 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 63 8 4 31077806760 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 63 8 5 31077806760 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 63 8 6 31077806760 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 63 8 7 31077806760 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 63 8 8 31077806760 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 63 8 9 31077806760 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 63 8 10 31077806760 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 63 8 11 31077806760 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 63 8 12 31077806760 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 63 8 13 31077806760 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 63 8 14 31077806760 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 63 8 15 31077806760 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 63 8 16 31077806760 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 63 8 17 31077806760 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 63 8 18 31077806760 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 63 8 19 31077806760 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 63 8 20 31077806760 = true := by
  decide +kernel

theorem exactSample_63_8 :
    ramseyMaxGap ((63 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ)/10) =
      ((31077806760 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 63 8 (by decide) 31077806760 95095760760 (by decide) ?_ (by decide +kernel)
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
