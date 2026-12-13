import CertificateBounds

private theorem cover_0 : scaledColumnCheck 61 23 0 34918884000 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 61 23 1 34918884000 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 61 23 2 34918884000 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 61 23 3 34918884000 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 61 23 4 34918884000 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 61 23 5 34918884000 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 61 23 6 34918884000 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 61 23 7 34918884000 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 61 23 8 34918884000 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 61 23 9 34918884000 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 61 23 10 34918884000 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 61 23 11 34918884000 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 61 23 12 34918884000 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 61 23 13 34918884000 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 61 23 14 34918884000 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 61 23 15 34918884000 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 61 23 16 34918884000 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 61 23 17 34918884000 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 61 23 18 34918884000 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 61 23 19 34918884000 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 61 23 20 34918884000 = true := by
  decide +kernel

theorem exactSample_61_23 :
    ramseyMaxGap ((61 : ℕ) : ℝ) 21 (((23 : ℕ) : ℝ)/10) =
      ((34918884000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 61 23 (by decide) 34918884000 29564655120 (by decide) ?_ (by decide +kernel)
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
