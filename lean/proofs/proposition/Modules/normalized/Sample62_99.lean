import CertificateBounds

private theorem cover_0 : scaledColumnCheck 62 99 0 32280568320 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 62 99 1 32280568320 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 62 99 2 32280568320 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 62 99 3 32280568320 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 62 99 4 32280568320 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 62 99 5 32280568320 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 62 99 6 32280568320 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 62 99 7 32280568320 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 62 99 8 32280568320 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 62 99 9 32280568320 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 62 99 10 32280568320 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 62 99 11 32280568320 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 62 99 12 32280568320 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 62 99 13 32280568320 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 62 99 14 32280568320 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 62 99 15 32280568320 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 62 99 16 32280568320 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 62 99 17 32280568320 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 62 99 18 32280568320 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 62 99 19 32280568320 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 62 99 20 32280568320 = true := by
  decide +kernel

theorem exactSample_62_99 :
    ramseyMaxGap ((62 : ℕ) : ℝ) 21 (((99 : ℕ) : ℝ)/10) =
      ((32280568320 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 62 99 (by decide) 32280568320 4112668560 (by decide) ?_ (by decide +kernel)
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
