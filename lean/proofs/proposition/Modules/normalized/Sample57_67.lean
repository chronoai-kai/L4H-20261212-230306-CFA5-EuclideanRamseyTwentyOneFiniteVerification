import CertificateBounds

private theorem cover_0 : scaledColumnCheck 57 67 0 31659788160 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 57 67 1 31659788160 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 57 67 2 31659788160 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 57 67 3 31659788160 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 57 67 4 31659788160 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 57 67 5 31659788160 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 57 67 6 31659788160 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 57 67 7 31659788160 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 57 67 8 31659788160 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 57 67 9 31659788160 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 57 67 10 31659788160 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 57 67 11 31659788160 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 57 67 12 31659788160 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 57 67 13 31659788160 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 57 67 14 31659788160 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 57 67 15 31659788160 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 57 67 16 31659788160 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 57 67 17 31659788160 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 57 67 18 31659788160 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 57 67 19 31659788160 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 57 67 20 31659788160 = true := by
  decide +kernel

theorem exactSample_57_67 :
    ramseyMaxGap ((57 : ℕ) : ℝ) 21 (((67 : ℕ) : ℝ)/10) =
      ((31659788160 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 57 67 (by decide) 31659788160 15829894080 (by decide) ?_ (by decide +kernel)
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
