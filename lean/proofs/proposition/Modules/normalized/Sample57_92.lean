import CertificateBounds

private theorem cover_0 : scaledColumnCheck 57 92 0 28866277440 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 57 92 1 28866277440 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 57 92 2 28866277440 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 57 92 3 28866277440 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 57 92 4 28866277440 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 57 92 5 28866277440 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 57 92 6 28866277440 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 57 92 7 28866277440 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 57 92 8 28866277440 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 57 92 9 28866277440 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 57 92 10 28866277440 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 57 92 11 28866277440 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 57 92 12 28866277440 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 57 92 13 28866277440 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 57 92 14 28866277440 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 57 92 15 28866277440 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 57 92 16 28866277440 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 57 92 17 28866277440 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 57 92 18 28866277440 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 57 92 19 28866277440 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 57 92 20 28866277440 = true := by
  decide +kernel

theorem exactSample_57_92 :
    ramseyMaxGap ((57 : ℕ) : ℝ) 21 (((92 : ℕ) : ℝ)/10) =
      ((28866277440 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 57 92 (by decide) 28866277440 34220506320 (by decide) ?_ (by decide +kernel)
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
