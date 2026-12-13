import CertificateBounds

private theorem cover_0 : scaledColumnCheck 33 38 0 18357356160 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 33 38 1 18357356160 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 33 38 2 18357356160 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 33 38 3 18357356160 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 33 38 4 18357356160 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 33 38 5 18357356160 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 33 38 6 18357356160 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 33 38 7 18357356160 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 33 38 8 18357356160 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 33 38 9 18357356160 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 33 38 10 18357356160 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 33 38 11 18357356160 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 33 38 12 18357356160 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 33 38 13 18357356160 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 33 38 14 18357356160 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 33 38 15 18357356160 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 33 38 16 18357356160 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 33 38 17 18357356160 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 33 38 18 18357356160 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 33 38 19 18357356160 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 33 38 20 18357356160 = true := by
  decide +kernel

theorem exactSample_33_38 :
    ramseyMaxGap ((33 : ℕ) : ℝ) 21 (((38 : ℕ) : ℝ)/10) =
      ((18357356160 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 33 38 (by decide) 18357356160 46491999840 (by decide) ?_ (by decide +kernel)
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
