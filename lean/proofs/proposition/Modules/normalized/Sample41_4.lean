import CertificateBounds

private theorem cover_0 : scaledColumnCheck 41 4 0 22183761600 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 41 4 1 22183761600 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 41 4 2 22183761600 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 41 4 3 22183761600 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 41 4 4 22183761600 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 41 4 5 22183761600 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 41 4 6 22183761600 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 41 4 7 22183761600 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 41 4 8 22183761600 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 41 4 9 22183761600 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 41 4 10 22183761600 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 41 4 11 22183761600 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 41 4 12 22183761600 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 41 4 13 22183761600 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 41 4 14 22183761600 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 41 4 15 22183761600 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 41 4 16 22183761600 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 41 4 17 22183761600 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 41 4 18 22183761600 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 41 4 19 22183761600 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 41 4 20 22183761600 = true := by
  decide +kernel

theorem exactSample_41_4 :
    ramseyMaxGap ((41 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ)/10) =
      ((22183761600 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 41 4 (by decide) 22183761600 23498354880 (by decide) ?_ (by decide +kernel)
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
