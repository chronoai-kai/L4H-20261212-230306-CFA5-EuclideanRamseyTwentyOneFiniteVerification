import CertificateBounds

private theorem cover_0 : scaledColumnCheck 43 6 0 22037695680 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 43 6 1 22037695680 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 43 6 2 22037695680 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 43 6 3 22037695680 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 43 6 4 22037695680 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 43 6 5 22037695680 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 43 6 6 22037695680 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 43 6 7 22037695680 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 43 6 8 22037695680 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 43 6 9 22037695680 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 43 6 10 22037695680 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 43 6 11 22037695680 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 43 6 12 22037695680 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 43 6 13 22037695680 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 43 6 14 22037695680 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 43 6 15 22037695680 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 43 6 16 22037695680 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 43 6 17 22037695680 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 43 6 18 22037695680 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 43 6 19 22037695680 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 43 6 20 22037695680 = true := by
  decide +kernel

theorem exactSample_43_6 :
    ramseyMaxGap ((43 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ)/10) =
      ((22037695680 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 43 6 (by decide) 22037695680 13773559800 (by decide) ?_ (by decide +kernel)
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
