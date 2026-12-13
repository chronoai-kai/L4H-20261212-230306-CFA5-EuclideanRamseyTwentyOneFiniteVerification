import CertificateBounds

private theorem cover_0 : scaledColumnCheck 21 2 0 10681070400 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 21 2 1 10681070400 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 21 2 2 10681070400 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 21 2 3 10681070400 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 21 2 4 10681070400 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 21 2 5 10681070400 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 21 2 6 10681070400 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 21 2 7 10681070400 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 21 2 8 10681070400 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 21 2 9 10681070400 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 21 2 10 10681070400 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 21 2 11 10681070400 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 21 2 12 10681070400 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 21 2 13 10681070400 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 21 2 14 10681070400 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 21 2 15 10681070400 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 21 2 16 10681070400 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 21 2 17 10681070400 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 21 2 18 10681070400 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 21 2 19 10681070400 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 21 2 20 10681070400 = true := by
  decide +kernel

theorem exactSample_21_2 :
    ramseyMaxGap ((21 : ℕ) : ℝ) 21 (((2 : ℕ) : ℝ)/10) =
      ((10681070400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 21 2 (by decide) 10681070400 12296924640 (by decide) ?_ (by decide +kernel)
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
