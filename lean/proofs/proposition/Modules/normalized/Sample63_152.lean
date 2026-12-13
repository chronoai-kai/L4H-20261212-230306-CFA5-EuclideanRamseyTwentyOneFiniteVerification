import CertificateBounds

private theorem cover_0 : scaledColumnCheck 63 152 0 34220506320 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 63 152 1 34220506320 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 63 152 2 34220506320 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 63 152 3 34220506320 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 63 152 4 34220506320 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 63 152 5 34220506320 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 63 152 6 34220506320 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 63 152 7 34220506320 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 63 152 8 34220506320 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 63 152 9 34220506320 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 63 152 10 34220506320 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 63 152 11 34220506320 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 63 152 12 34220506320 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 63 152 13 34220506320 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 63 152 14 34220506320 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 63 152 15 34220506320 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 63 152 16 34220506320 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 63 152 17 34220506320 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 63 152 18 34220506320 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 63 152 19 34220506320 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 63 152 20 34220506320 = true := by
  decide +kernel

theorem exactSample_63_152 :
    ramseyMaxGap ((63 : ℕ) : ℝ) 21 (((152 : ℕ) : ℝ)/10) =
      ((34220506320 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 63 152 (by decide) 34220506320 91953061200 (by decide) ?_ (by decide +kernel)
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
