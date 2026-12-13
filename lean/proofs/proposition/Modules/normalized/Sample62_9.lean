import CertificateBounds

private theorem cover_0 : scaledColumnCheck 62 9 0 31659788160 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 62 9 1 31659788160 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 62 9 2 31659788160 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 62 9 3 31659788160 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 62 9 4 31659788160 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 62 9 5 31659788160 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 62 9 6 31659788160 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 62 9 7 31659788160 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 62 9 8 31659788160 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 62 9 9 31659788160 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 62 9 10 31659788160 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 62 9 11 31659788160 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 62 9 12 31659788160 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 62 9 13 31659788160 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 62 9 14 31659788160 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 62 9 15 31659788160 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 62 9 16 31659788160 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 62 9 17 31659788160 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 62 9 18 31659788160 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 62 9 19 31659788160 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 62 9 20 31659788160 = true := by
  decide +kernel

theorem exactSample_62_9 :
    ramseyMaxGap ((62 : ℕ) : ℝ) 21 (((9 : ℕ) : ℝ)/10) =
      ((31659788160 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 62 9 (by decide) 31659788160 30263032800 (by decide) ?_ (by decide +kernel)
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
