import CertificateBounds

private theorem cover_0 : scaledColumnCheck 21 8 0 11639628000 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 21 8 1 11639628000 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 21 8 2 11639628000 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 21 8 3 11639628000 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 21 8 4 11639628000 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 21 8 5 11639628000 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 21 8 6 11639628000 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 21 8 7 11639628000 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 21 8 8 11639628000 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 21 8 9 11639628000 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 21 8 10 11639628000 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 21 8 11 11639628000 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 21 8 12 11639628000 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 21 8 13 11639628000 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 21 8 14 11639628000 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 21 8 15 11639628000 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 21 8 16 11639628000 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 21 8 17 11639628000 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 21 8 18 11639628000 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 21 8 19 11639628000 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 21 8 20 11639628000 = true := by
  decide +kernel

theorem exactSample_21_8 :
    ramseyMaxGap ((21 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ)/10) =
      ((11639628000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 21 8 (by decide) 11639628000 6052606560 (by decide) ?_ (by decide +kernel)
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
