import CertificateBounds

private theorem cover_0 : scaledColumnCheck 32 51 0 17459442000 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 32 51 1 17459442000 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 32 51 2 17459442000 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 32 51 3 17459442000 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 32 51 4 17459442000 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 32 51 5 17459442000 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 32 51 6 17459442000 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 32 51 7 17459442000 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 32 51 8 17459442000 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 32 51 9 17459442000 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 32 51 10 17459442000 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 32 51 11 17459442000 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 32 51 12 17459442000 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 32 51 13 17459442000 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 32 51 14 17459442000 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 32 51 15 17459442000 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 32 51 16 17459442000 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 32 51 17 17459442000 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 32 51 18 17459442000 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 32 51 19 17459442000 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 32 51 20 17459442000 = true := by
  decide +kernel

theorem exactSample_32_51 :
    ramseyMaxGap ((32 : ℕ) : ℝ) 21 (((51 : ℕ) : ℝ)/10) =
      ((17459442000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 32 51 (by decide) 17459442000 60526065600 (by decide) ?_ (by decide +kernel)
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
