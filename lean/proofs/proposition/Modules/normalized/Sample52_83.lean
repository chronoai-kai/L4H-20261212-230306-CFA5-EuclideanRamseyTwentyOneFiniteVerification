import CertificateBounds

private theorem cover_0 : scaledColumnCheck 52 83 0 27314327040 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 52 83 1 27314327040 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 52 83 2 27314327040 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 52 83 3 27314327040 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 52 83 4 27314327040 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 52 83 5 27314327040 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 52 83 6 27314327040 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 52 83 7 27314327040 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 52 83 8 27314327040 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 52 83 9 27314327040 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 52 83 10 27314327040 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 52 83 11 27314327040 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 52 83 12 27314327040 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 52 83 13 27314327040 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 52 83 14 27314327040 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 52 83 15 27314327040 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 52 83 16 27314327040 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 52 83 17 27314327040 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 52 83 18 27314327040 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 52 83 19 27314327040 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 52 83 20 27314327040 = true := by
  decide +kernel

theorem exactSample_52_83 :
    ramseyMaxGap ((52 : ℕ) : ℝ) 21 (((83 : ℕ) : ℝ)/10) =
      ((27314327040 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 52 83 (by decide) 27314327040 3569485920 (by decide) ?_ (by decide +kernel)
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
