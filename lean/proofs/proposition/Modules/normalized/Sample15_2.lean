import CertificateBounds

private theorem cover_0 : scaledColumnCheck 15 2 0 7449361920 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 15 2 1 7449361920 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 15 2 2 7449361920 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 15 2 3 7449361920 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 15 2 4 7449361920 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 15 2 5 7449361920 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 15 2 6 7449361920 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 15 2 7 7449361920 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 15 2 8 7449361920 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 15 2 9 7449361920 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 15 2 10 7449361920 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 15 2 11 7449361920 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 15 2 12 7449361920 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 15 2 13 7449361920 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 15 2 14 7449361920 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 15 2 15 7449361920 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 15 2 16 7449361920 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 15 2 17 7449361920 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 15 2 18 7449361920 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 15 2 19 7449361920 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 15 2 20 7449361920 = true := by
  decide +kernel

theorem exactSample_15_2 :
    ramseyMaxGap ((15 : ℕ) : ℝ) 21 (((2 : ℕ) : ℝ)/10) =
      ((7449361920 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 15 2 (by decide) 7449361920 6285399120 (by decide) ?_ (by decide +kernel)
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
