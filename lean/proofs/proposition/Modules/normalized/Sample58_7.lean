import CertificateBounds

private theorem cover_0 : scaledColumnCheck 58 7 0 31260715200 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 58 7 1 31260715200 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 58 7 2 31260715200 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 58 7 3 31260715200 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 58 7 4 31260715200 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 58 7 5 31260715200 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 58 7 6 31260715200 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 58 7 7 31260715200 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 58 7 8 31260715200 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 58 7 9 31260715200 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 58 7 10 31260715200 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 58 7 11 31260715200 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 58 7 12 31260715200 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 58 7 13 31260715200 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 58 7 14 31260715200 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 58 7 15 31260715200 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 58 7 16 31260715200 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 58 7 17 31260715200 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 58 7 18 31260715200 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 58 7 19 31260715200 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 58 7 20 31260715200 = true := by
  decide +kernel

theorem exactSample_58_7 :
    ramseyMaxGap ((58 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((31260715200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 58 7 (by decide) 31260715200 25274620800 (by decide) ?_ (by decide +kernel)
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
