import CertificateBounds

private theorem cover_0 : scaledColumnCheck 6 1 0 2793510720 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 6 1 1 2793510720 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 6 1 2 2793510720 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 6 1 3 2793510720 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 6 1 4 2793510720 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 6 1 5 2793510720 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 6 1 6 2793510720 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 6 1 7 2793510720 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 6 1 8 2793510720 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 6 1 9 2793510720 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 6 1 10 2793510720 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 6 1 11 2793510720 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 6 1 12 2793510720 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 6 1 13 2793510720 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 6 1 14 2793510720 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 6 1 15 2793510720 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 6 1 16 2793510720 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 6 1 17 2793510720 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 6 1 18 2793510720 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 6 1 19 2793510720 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 6 1 20 2793510720 = true := by
  decide +kernel

theorem exactSample_6_1 :
    ramseyMaxGap ((6 : ℕ) : ℝ) 21 (((1 : ℕ) : ℝ)/10) =
      ((2793510720 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 6 1 (by decide) 2793510720 465585120 (by decide) ?_ (by decide +kernel)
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
