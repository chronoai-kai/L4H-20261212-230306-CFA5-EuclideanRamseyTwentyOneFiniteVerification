import CertificateBounds

private theorem cover_0 : scaledColumnCheck 55 6 0 29099070000 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 55 6 1 29099070000 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 55 6 2 29099070000 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 55 6 3 29099070000 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 55 6 4 29099070000 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 55 6 5 29099070000 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 55 6 6 29099070000 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 55 6 7 29099070000 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 55 6 8 29099070000 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 55 6 9 29099070000 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 55 6 10 29099070000 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 55 6 11 29099070000 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 55 6 12 29099070000 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 55 6 13 29099070000 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 55 6 14 29099070000 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 55 6 15 29099070000 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 55 6 16 29099070000 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 55 6 17 29099070000 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 55 6 18 29099070000 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 55 6 19 29099070000 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 55 6 20 29099070000 = true := by
  decide +kernel

theorem exactSample_55_6 :
    ramseyMaxGap ((55 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ)/10) =
      ((29099070000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 55 6 (by decide) 29099070000 36082846800 (by decide) ?_ (by decide +kernel)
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
