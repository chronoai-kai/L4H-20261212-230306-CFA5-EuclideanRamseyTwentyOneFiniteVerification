import CertificateBounds

private theorem cover_0 : scaledColumnCheck 60 97 0 31659788160 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 60 97 1 31659788160 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 60 97 2 31659788160 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 60 97 3 31659788160 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 60 97 4 31659788160 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 60 97 5 31659788160 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 60 97 6 31659788160 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 60 97 7 31659788160 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 60 97 8 31659788160 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 60 97 9 31659788160 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 60 97 10 31659788160 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 60 97 11 31659788160 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 60 97 12 31659788160 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 60 97 13 31659788160 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 60 97 14 31659788160 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 60 97 15 31659788160 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 60 97 16 31659788160 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 60 97 17 31659788160 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 60 97 18 31659788160 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 60 97 19 31659788160 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 60 97 20 31659788160 = true := by
  decide +kernel

theorem exactSample_60_97 :
    ramseyMaxGap ((60 : ℕ) : ℝ) 21 (((97 : ℕ) : ℝ)/10) =
      ((31659788160 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 60 97 (by decide) 31659788160 84503699280 (by decide) ?_ (by decide +kernel)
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
