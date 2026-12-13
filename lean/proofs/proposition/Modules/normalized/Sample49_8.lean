import CertificateBounds

private theorem cover_0 : scaledColumnCheck 49 8 0 24676011360 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 49 8 1 24676011360 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 49 8 2 24676011360 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 49 8 3 24676011360 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 49 8 4 24676011360 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 49 8 5 24676011360 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 49 8 6 24676011360 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 49 8 7 24676011360 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 49 8 8 24676011360 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 49 8 9 24676011360 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 49 8 10 24676011360 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 49 8 11 24676011360 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 49 8 12 24676011360 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 49 8 13 24676011360 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 49 8 14 24676011360 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 49 8 15 24676011360 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 49 8 16 24676011360 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 49 8 17 24676011360 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 49 8 18 24676011360 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 49 8 19 24676011360 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 49 8 20 24676011360 = true := by
  decide +kernel

theorem exactSample_49_8 :
    ramseyMaxGap ((49 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ)/10) =
      ((24676011360 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 49 8 (by decide) 24676011360 19787367600 (by decide) ?_ (by decide +kernel)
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
