import CertificateBounds

private theorem cover_0 : scaledColumnCheck 40 7 0 18830331520 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 40 7 1 18830331520 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 40 7 2 18830331520 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 40 7 3 18830331520 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 40 7 4 18830331520 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 40 7 5 18830331520 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 40 7 6 18830331520 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 40 7 7 18830331520 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 40 7 8 18830331520 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 40 7 9 18830331520 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 40 7 10 18830331520 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 40 7 11 18830331520 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 40 7 12 18830331520 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 40 7 13 18830331520 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 40 7 14 18830331520 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 40 7 15 18830331520 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 40 7 16 18830331520 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 40 7 17 18830331520 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 40 7 18 18830331520 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 40 7 19 18830331520 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 40 7 20 18830331520 = true := by
  decide +kernel

theorem exactSample_40_7 :
    ramseyMaxGap ((40 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((18830331520 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 40 7 (by decide) 18830331520 55352897600 (by decide) ?_ (by decide +kernel)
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
