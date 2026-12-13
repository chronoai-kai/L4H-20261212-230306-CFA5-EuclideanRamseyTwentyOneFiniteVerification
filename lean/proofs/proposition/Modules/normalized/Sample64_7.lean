import CertificateBounds

private theorem cover_0 : scaledColumnCheck 64 7 0 33754921200 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 64 7 1 33754921200 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 64 7 2 33754921200 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 64 7 3 33754921200 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 64 7 4 33754921200 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 64 7 5 33754921200 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 64 7 6 33754921200 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 64 7 7 33754921200 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 64 7 8 33754921200 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 64 7 9 33754921200 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 64 7 10 33754921200 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 64 7 11 33754921200 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 64 7 12 33754921200 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 64 7 13 33754921200 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 64 7 14 33754921200 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 64 7 15 33754921200 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 64 7 16 33754921200 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 64 7 17 33754921200 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 64 7 18 33754921200 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 64 7 19 33754921200 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 64 7 20 33754921200 = true := by
  decide +kernel

theorem exactSample_64_7 :
    ramseyMaxGap ((64 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((33754921200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 64 7 (by decide) 33754921200 41902660800 (by decide) ?_ (by decide +kernel)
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
