import CertificateBounds

private theorem cover_0 : scaledColumnCheck 29 70 0 15597101520 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 29 70 1 15597101520 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 29 70 2 15597101520 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 29 70 3 15597101520 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 29 70 4 15597101520 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 29 70 5 15597101520 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 29 70 6 15597101520 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 29 70 7 15597101520 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 29 70 8 15597101520 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 29 70 9 15597101520 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 29 70 10 15597101520 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 29 70 11 15597101520 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 29 70 12 15597101520 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 29 70 13 15597101520 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 29 70 14 15597101520 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 29 70 15 15597101520 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 29 70 16 15597101520 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 29 70 17 15597101520 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 29 70 18 15597101520 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 29 70 19 15597101520 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 29 70 20 15597101520 = true := by
  decide +kernel

theorem exactSample_29_70 :
    ramseyMaxGap ((29 : ℕ) : ℝ) 21 (((70 : ℕ) : ℝ)/10) =
      ((15597101520 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 29 70 (by decide) 15597101520 42135453360 (by decide) ?_ (by decide +kernel)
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
