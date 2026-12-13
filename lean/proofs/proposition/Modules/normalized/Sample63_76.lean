import CertificateBounds

private theorem cover_0 : scaledColumnCheck 63 76 0 34918884000 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 63 76 1 34918884000 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 63 76 2 34918884000 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 63 76 3 34918884000 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 63 76 4 34918884000 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 63 76 5 34918884000 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 63 76 6 34918884000 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 63 76 7 34918884000 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 63 76 8 34918884000 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 63 76 9 34918884000 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 63 76 10 34918884000 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 63 76 11 34918884000 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 63 76 12 34918884000 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 63 76 13 34918884000 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 63 76 14 34918884000 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 63 76 15 34918884000 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 63 76 16 34918884000 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 63 76 17 34918884000 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 63 76 18 34918884000 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 63 76 19 34918884000 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 63 76 20 34918884000 = true := by
  decide +kernel

theorem exactSample_63_76 :
    ramseyMaxGap ((63 : ℕ) : ℝ) 21 (((76 : ℕ) : ℝ)/10) =
      ((34918884000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 63 76 (by decide) 34918884000 86133247200 (by decide) ?_ (by decide +kernel)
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
