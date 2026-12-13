import CertificateBounds

private theorem cover_0 : scaledColumnCheck 47 6 0 23162859720 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 47 6 1 23162859720 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 47 6 2 23162859720 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 47 6 3 23162859720 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 47 6 4 23162859720 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 47 6 5 23162859720 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 47 6 6 23162859720 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 47 6 7 23162859720 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 47 6 8 23162859720 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 47 6 9 23162859720 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 47 6 10 23162859720 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 47 6 11 23162859720 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 47 6 12 23162859720 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 47 6 13 23162859720 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 47 6 14 23162859720 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 47 6 15 23162859720 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 47 6 16 23162859720 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 47 6 17 23162859720 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 47 6 18 23162859720 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 47 6 19 23162859720 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 47 6 20 23162859720 = true := by
  decide +kernel

theorem exactSample_47_6 :
    ramseyMaxGap ((47 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ)/10) =
      ((23162859720 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 47 6 (by decide) 23162859720 70885334520 (by decide) ?_ (by decide +kernel)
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
