import CertificateBounds

private theorem cover_0 : scaledColumnCheck 25 4 0 13501968480 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 25 4 1 13501968480 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 25 4 2 13501968480 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 25 4 3 13501968480 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 25 4 4 13501968480 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 25 4 5 13501968480 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 25 4 6 13501968480 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 25 4 7 13501968480 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 25 4 8 13501968480 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 25 4 9 13501968480 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 25 4 10 13501968480 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 25 4 11 13501968480 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 25 4 12 13501968480 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 25 4 13 13501968480 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 25 4 14 13501968480 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 25 4 15 13501968480 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 25 4 16 13501968480 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 25 4 17 13501968480 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 25 4 18 13501968480 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 25 4 19 13501968480 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 25 4 20 13501968480 = true := by
  decide +kernel

theorem exactSample_25_4 :
    ramseyMaxGap ((25 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ)/10) =
      ((13501968480 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 25 4 (by decide) 13501968480 10475665200 (by decide) ?_ (by decide +kernel)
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
