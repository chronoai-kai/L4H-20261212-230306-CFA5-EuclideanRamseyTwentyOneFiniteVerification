import CertificateBounds

private theorem cover_0 : scaledColumnCheck 37 14 0 20951330400 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 37 14 1 20951330400 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 37 14 2 20951330400 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 37 14 3 20951330400 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 37 14 4 20951330400 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 37 14 5 20951330400 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 37 14 6 20951330400 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 37 14 7 20951330400 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 37 14 8 20951330400 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 37 14 9 20951330400 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 37 14 10 20951330400 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 37 14 11 20951330400 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 37 14 12 20951330400 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 37 14 13 20951330400 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 37 14 14 20951330400 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 37 14 15 20951330400 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 37 14 16 20951330400 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 37 14 17 20951330400 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 37 14 18 20951330400 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 37 14 19 20951330400 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 37 14 20 20951330400 = true := by
  decide +kernel

theorem exactSample_37_14 :
    ramseyMaxGap ((37 : ℕ) : ℝ) 21 (((14 : ℕ) : ℝ)/10) =
      ((20951330400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 37 14 (by decide) 20951330400 17692234560 (by decide) ?_ (by decide +kernel)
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
