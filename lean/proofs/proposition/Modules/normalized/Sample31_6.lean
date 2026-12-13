import CertificateBounds

private theorem cover_0 : scaledColumnCheck 31 6 0 17445748320 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 31 6 1 17445748320 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 31 6 2 17445748320 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 31 6 3 17445748320 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 31 6 4 17445748320 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 31 6 5 17445748320 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 31 6 6 17445748320 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 31 6 7 17445748320 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 31 6 8 17445748320 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 31 6 9 17445748320 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 31 6 10 17445748320 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 31 6 11 17445748320 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 31 6 12 17445748320 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 31 6 13 17445748320 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 31 6 14 17445748320 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 31 6 15 17445748320 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 31 6 16 17445748320 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 31 6 17 17445748320 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 31 6 18 17445748320 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 31 6 19 17445748320 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 31 6 20 17445748320 = true := by
  decide +kernel

theorem exactSample_31_6 :
    ramseyMaxGap ((31 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ)/10) =
      ((17445748320 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 31 6 (by decide) 17445748320 41382300960 (by decide) ?_ (by decide +kernel)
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
