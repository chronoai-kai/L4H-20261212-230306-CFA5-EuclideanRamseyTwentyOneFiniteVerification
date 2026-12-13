import CertificateBounds

private theorem cover_0 : scaledColumnCheck 16 3 0 7914947040 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 16 3 1 7914947040 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 16 3 2 7914947040 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 16 3 3 7914947040 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 16 3 4 7914947040 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 16 3 5 7914947040 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 16 3 6 7914947040 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 16 3 7 7914947040 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 16 3 8 7914947040 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 16 3 9 7914947040 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 16 3 10 7914947040 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 16 3 11 7914947040 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 16 3 12 7914947040 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 16 3 13 7914947040 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 16 3 14 7914947040 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 16 3 15 7914947040 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 16 3 16 7914947040 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 16 3 17 7914947040 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 16 3 18 7914947040 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 16 3 19 7914947040 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 16 3 20 7914947040 = true := by
  decide +kernel

theorem exactSample_16_3 :
    ramseyMaxGap ((16 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ)/10) =
      ((7914947040 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 16 3 (by decide) 7914947040 21184122960 (by decide) ?_ (by decide +kernel)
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
