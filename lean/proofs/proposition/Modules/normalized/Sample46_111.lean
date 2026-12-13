import CertificateBounds

private theorem cover_0 : scaledColumnCheck 46 111 0 24908803920 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 46 111 1 24908803920 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 46 111 2 24908803920 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 46 111 3 24908803920 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 46 111 4 24908803920 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 46 111 5 24908803920 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 46 111 6 24908803920 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 46 111 7 24908803920 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 46 111 8 24908803920 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 46 111 9 24908803920 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 46 111 10 24908803920 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 46 111 11 24908803920 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 46 111 12 24908803920 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 46 111 13 24908803920 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 46 111 14 24908803920 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 46 111 15 24908803920 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 46 111 16 24908803920 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 46 111 17 24908803920 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 46 111 18 24908803920 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 46 111 19 24908803920 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 46 111 20 24908803920 = true := by
  decide +kernel

theorem exactSample_46_111 :
    ramseyMaxGap ((46 : ℕ) : ℝ) 21 (((111 : ℕ) : ℝ)/10) =
      ((24908803920 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 46 111 (by decide) 24908803920 67044257280 (by decide) ?_ (by decide +kernel)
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
