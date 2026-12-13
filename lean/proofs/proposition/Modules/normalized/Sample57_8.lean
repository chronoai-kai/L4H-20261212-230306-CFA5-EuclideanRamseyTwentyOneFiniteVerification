import CertificateBounds

private theorem cover_0 : scaledColumnCheck 57 8 0 28866277440 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 57 8 1 28866277440 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 57 8 2 28866277440 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 57 8 3 28866277440 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 57 8 4 28866277440 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 57 8 5 28866277440 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 57 8 6 28866277440 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 57 8 7 28866277440 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 57 8 8 28866277440 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 57 8 9 28866277440 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 57 8 10 28866277440 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 57 8 11 28866277440 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 57 8 12 28866277440 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 57 8 13 28866277440 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 57 8 14 28866277440 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 57 8 15 28866277440 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 57 8 16 28866277440 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 57 8 17 28866277440 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 57 8 18 28866277440 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 57 8 19 28866277440 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 57 8 20 28866277440 = true := by
  decide +kernel

theorem exactSample_57_8 :
    ramseyMaxGap ((57 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ)/10) =
      ((28866277440 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 57 8 (by decide) 28866277440 18041423400 (by decide) ?_ (by decide +kernel)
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
