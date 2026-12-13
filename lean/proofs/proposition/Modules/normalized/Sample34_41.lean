import CertificateBounds

private theorem cover_0 : scaledColumnCheck 34 41 0 18623404800 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 34 41 1 18623404800 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 34 41 2 18623404800 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 34 41 3 18623404800 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 34 41 4 18623404800 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 34 41 5 18623404800 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 34 41 6 18623404800 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 34 41 7 18623404800 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 34 41 8 18623404800 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 34 41 9 18623404800 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 34 41 10 18623404800 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 34 41 11 18623404800 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 34 41 12 18623404800 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 34 41 13 18623404800 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 34 41 14 18623404800 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 34 41 15 18623404800 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 34 41 16 18623404800 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 34 41 17 18623404800 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 34 41 18 18623404800 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 34 41 19 18623404800 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 34 41 20 18623404800 = true := by
  decide +kernel

theorem exactSample_34_41 :
    ramseyMaxGap ((34 : ℕ) : ℝ) 21 (((41 : ℕ) : ℝ)/10) =
      ((18623404800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 34 41 (by decide) 18623404800 46558512000 (by decide) ?_ (by decide +kernel)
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
