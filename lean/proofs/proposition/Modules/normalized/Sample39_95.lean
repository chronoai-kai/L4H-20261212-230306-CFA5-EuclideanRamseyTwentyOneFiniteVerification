import CertificateBounds

private theorem cover_0 : scaledColumnCheck 39 95 0 20951330400 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 39 95 1 20951330400 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 39 95 2 20951330400 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 39 95 3 20951330400 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 39 95 4 20951330400 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 39 95 5 20951330400 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 39 95 6 20951330400 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 39 95 7 20951330400 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 39 95 8 20951330400 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 39 95 9 20951330400 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 39 95 10 20951330400 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 39 95 11 20951330400 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 39 95 12 20951330400 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 39 95 13 20951330400 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 39 95 14 20951330400 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 39 95 15 20951330400 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 39 95 16 20951330400 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 39 95 17 20951330400 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 39 95 18 20951330400 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 39 95 19 20951330400 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 39 95 20 20951330400 = true := by
  decide +kernel

theorem exactSample_39_95 :
    ramseyMaxGap ((39 : ℕ) : ℝ) 21 (((95 : ℕ) : ℝ)/10) =
      ((20951330400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 39 95 (by decide) 20951330400 10475665200 (by decide) ?_ (by decide +kernel)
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
