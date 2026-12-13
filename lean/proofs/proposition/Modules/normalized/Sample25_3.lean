import CertificateBounds

private theorem cover_0 : scaledColumnCheck 25 3 0 13634992800 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 25 3 1 13634992800 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 25 3 2 13634992800 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 25 3 3 13634992800 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 25 3 4 13634992800 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 25 3 5 13634992800 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 25 3 6 13634992800 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 25 3 7 13634992800 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 25 3 8 13634992800 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 25 3 9 13634992800 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 25 3 10 13634992800 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 25 3 11 13634992800 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 25 3 12 13634992800 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 25 3 13 13634992800 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 25 3 14 13634992800 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 25 3 15 13634992800 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 25 3 16 13634992800 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 25 3 17 13634992800 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 25 3 18 13634992800 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 25 3 19 13634992800 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 25 3 20 13634992800 = true := by
  decide +kernel

theorem exactSample_25_3 :
    ramseyMaxGap ((25 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ)/10) =
      ((13634992800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 25 3 (by decide) 13634992800 10974506400 (by decide) ?_ (by decide +kernel)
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
