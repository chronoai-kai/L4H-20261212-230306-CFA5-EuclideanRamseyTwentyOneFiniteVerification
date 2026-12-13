import CertificateBounds

private theorem cover_0 : scaledColumnCheck 57 7 0 29597911200 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 57 7 1 29597911200 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 57 7 2 29597911200 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 57 7 3 29597911200 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 57 7 4 29597911200 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 57 7 5 29597911200 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 57 7 6 29597911200 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 57 7 7 29597911200 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 57 7 8 29597911200 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 57 7 9 29597911200 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 57 7 10 29597911200 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 57 7 11 29597911200 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 57 7 12 29597911200 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 57 7 13 29597911200 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 57 7 14 29597911200 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 57 7 15 29597911200 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 57 7 16 29597911200 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 57 7 17 29597911200 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 57 7 18 29597911200 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 57 7 19 29597911200 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 57 7 20 29597911200 = true := by
  decide +kernel

theorem exactSample_57_7 :
    ramseyMaxGap ((57 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((29597911200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 57 7 (by decide) 29597911200 24276938400 (by decide) ?_ (by decide +kernel)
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
