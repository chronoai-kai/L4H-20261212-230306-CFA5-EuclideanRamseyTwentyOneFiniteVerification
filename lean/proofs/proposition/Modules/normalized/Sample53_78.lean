import CertificateBounds

private theorem cover_0 : scaledColumnCheck 53 78 0 28932789600 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 53 78 1 28932789600 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 53 78 2 28932789600 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 53 78 3 28932789600 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 53 78 4 28932789600 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 53 78 5 28932789600 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 53 78 6 28932789600 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 53 78 7 28932789600 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 53 78 8 28932789600 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 53 78 9 28932789600 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 53 78 10 28932789600 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 53 78 11 28932789600 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 53 78 12 28932789600 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 53 78 13 28932789600 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 53 78 14 28932789600 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 53 78 15 28932789600 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 53 78 16 28932789600 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 53 78 17 28932789600 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 53 78 18 28932789600 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 53 78 19 28932789600 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 53 78 20 28932789600 = true := by
  decide +kernel

theorem exactSample_53_78 :
    ramseyMaxGap ((53 : ℕ) : ℝ) 21 (((78 : ℕ) : ℝ)/10) =
      ((28932789600 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 53 78 (by decide) 28932789600 41171027040 (by decide) ?_ (by decide +kernel)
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
