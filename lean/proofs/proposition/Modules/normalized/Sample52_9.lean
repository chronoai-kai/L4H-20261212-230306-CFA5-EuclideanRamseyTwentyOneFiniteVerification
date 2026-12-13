import CertificateBounds

private theorem cover_0 : scaledColumnCheck 52 9 0 23589646080 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 52 9 1 23589646080 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 52 9 2 23589646080 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 52 9 3 23589646080 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 52 9 4 23589646080 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 52 9 5 23589646080 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 52 9 6 23589646080 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 52 9 7 23589646080 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 52 9 8 23589646080 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 52 9 9 23589646080 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 52 9 10 23589646080 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 52 9 11 23589646080 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 52 9 12 23589646080 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 52 9 13 23589646080 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 52 9 14 23589646080 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 52 9 15 23589646080 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 52 9 16 23589646080 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 52 9 17 23589646080 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 52 9 18 23589646080 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 52 9 19 23589646080 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 52 9 20 23589646080 = true := by
  decide +kernel

theorem exactSample_52_9 :
    ramseyMaxGap ((52 : ℕ) : ℝ) 21 (((9 : ℕ) : ℝ)/10) =
      ((23589646080 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 52 9 (by decide) 23589646080 55559824320 (by decide) ?_ (by decide +kernel)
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
