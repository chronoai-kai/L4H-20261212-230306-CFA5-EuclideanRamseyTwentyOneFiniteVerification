import CertificateBounds

private theorem cover_0 : scaledColumnCheck 41 99 0 21882500640 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 41 99 1 21882500640 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 41 99 2 21882500640 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 41 99 3 21882500640 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 41 99 4 21882500640 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 41 99 5 21882500640 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 41 99 6 21882500640 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 41 99 7 21882500640 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 41 99 8 21882500640 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 41 99 9 21882500640 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 41 99 10 21882500640 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 41 99 11 21882500640 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 41 99 12 21882500640 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 41 99 13 21882500640 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 41 99 14 21882500640 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 41 99 15 21882500640 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 41 99 16 21882500640 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 41 99 17 21882500640 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 41 99 18 21882500640 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 41 99 19 21882500640 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 41 99 20 21882500640 = true := by
  decide +kernel

theorem exactSample_41_99 :
    ramseyMaxGap ((41 : ℕ) : ℝ) 21 (((99 : ℕ) : ℝ)/10) =
      ((21882500640 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 41 99 (by decide) 21882500640 59362102800 (by decide) ?_ (by decide +kernel)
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
