import CertificateBounds

private theorem cover_0 : scaledColumnCheck 44 53 0 23279256000 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 44 53 1 23279256000 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 44 53 2 23279256000 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 44 53 3 23279256000 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 44 53 4 23279256000 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 44 53 5 23279256000 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 44 53 6 23279256000 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 44 53 7 23279256000 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 44 53 8 23279256000 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 44 53 9 23279256000 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 44 53 10 23279256000 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 44 53 11 23279256000 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 44 53 12 23279256000 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 44 53 13 23279256000 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 44 53 14 23279256000 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 44 53 15 23279256000 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 44 53 16 23279256000 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 44 53 17 23279256000 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 44 53 18 23279256000 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 44 53 19 23279256000 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 44 53 20 23279256000 = true := by
  decide +kernel

theorem exactSample_44_53 :
    ramseyMaxGap ((44 : ℕ) : ℝ) 21 (((53 : ℕ) : ℝ)/10) =
      ((23279256000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 44 53 (by decide) 23279256000 60526065600 (by decide) ?_ (by decide +kernel)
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
