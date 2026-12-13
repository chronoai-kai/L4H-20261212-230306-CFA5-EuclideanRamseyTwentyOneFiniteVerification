import CertificateBounds

private theorem cover_0 : scaledColumnCheck 31 75 0 17459442000 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 31 75 1 17459442000 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 31 75 2 17459442000 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 31 75 3 17459442000 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 31 75 4 17459442000 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 31 75 5 17459442000 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 31 75 6 17459442000 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 31 75 7 17459442000 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 31 75 8 17459442000 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 31 75 9 17459442000 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 31 75 10 17459442000 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 31 75 11 17459442000 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 31 75 12 17459442000 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 31 75 13 17459442000 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 31 75 14 17459442000 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 31 75 15 17459442000 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 31 75 16 17459442000 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 31 75 17 17459442000 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 31 75 18 17459442000 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 31 75 19 17459442000 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 31 75 20 17459442000 = true := by
  decide +kernel

theorem exactSample_31_75 :
    ramseyMaxGap ((31 : ℕ) : ℝ) 21 (((75 : ℕ) : ℝ)/10) =
      ((17459442000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 31 75 (by decide) 17459442000 11639628000 (by decide) ?_ (by decide +kernel)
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
