import CertificateBounds

private theorem cover_0 : scaledColumnCheck 43 69 0 23279256000 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 43 69 1 23279256000 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 43 69 2 23279256000 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 43 69 3 23279256000 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 43 69 4 23279256000 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 43 69 5 23279256000 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 43 69 6 23279256000 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 43 69 7 23279256000 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 43 69 8 23279256000 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 43 69 9 23279256000 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 43 69 10 23279256000 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 43 69 11 23279256000 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 43 69 12 23279256000 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 43 69 13 23279256000 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 43 69 14 23279256000 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 43 69 15 23279256000 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 43 69 16 23279256000 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 43 69 17 23279256000 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 43 69 18 23279256000 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 43 69 19 23279256000 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 43 69 20 23279256000 = true := by
  decide +kernel

theorem exactSample_43_69 :
    ramseyMaxGap ((43 : ℕ) : ℝ) 21 (((69 : ℕ) : ℝ)/10) =
      ((23279256000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 43 69 (by decide) 23279256000 60758858160 (by decide) ?_ (by decide +kernel)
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
