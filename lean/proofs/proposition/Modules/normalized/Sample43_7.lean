import CertificateBounds

private theorem cover_0 : scaledColumnCheck 43 7 0 21882500640 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 43 7 1 21882500640 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 43 7 2 21882500640 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 43 7 3 21882500640 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 43 7 4 21882500640 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 43 7 5 21882500640 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 43 7 6 21882500640 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 43 7 7 21882500640 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 43 7 8 21882500640 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 43 7 9 21882500640 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 43 7 10 21882500640 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 43 7 11 21882500640 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 43 7 12 21882500640 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 43 7 13 21882500640 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 43 7 14 21882500640 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 43 7 15 21882500640 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 43 7 16 21882500640 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 43 7 17 21882500640 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 43 7 18 21882500640 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 43 7 19 21882500640 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 43 7 20 21882500640 = true := by
  decide +kernel

theorem exactSample_43_7 :
    ramseyMaxGap ((43 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((21882500640 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 43 7 (by decide) 21882500640 17459442000 (by decide) ?_ (by decide +kernel)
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
