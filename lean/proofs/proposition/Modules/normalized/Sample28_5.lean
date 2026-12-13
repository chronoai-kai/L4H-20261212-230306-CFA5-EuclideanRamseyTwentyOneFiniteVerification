import CertificateBounds

private theorem cover_0 : scaledColumnCheck 28 5 0 14484870400 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 28 5 1 14484870400 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 28 5 2 14484870400 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 28 5 3 14484870400 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 28 5 4 14484870400 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 28 5 5 14484870400 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 28 5 6 14484870400 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 28 5 7 14484870400 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 28 5 8 14484870400 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 28 5 9 14484870400 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 28 5 10 14484870400 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 28 5 11 14484870400 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 28 5 12 14484870400 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 28 5 13 14484870400 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 28 5 14 14484870400 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 28 5 15 14484870400 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 28 5 16 14484870400 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 28 5 17 14484870400 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 28 5 18 14484870400 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 28 5 19 14484870400 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 28 5 20 14484870400 = true := by
  decide +kernel

theorem exactSample_28_5 :
    ramseyMaxGap ((28 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((14484870400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 28 5 (by decide) 14484870400 38281443200 (by decide) ?_ (by decide +kernel)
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
