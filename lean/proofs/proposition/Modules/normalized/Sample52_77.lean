import CertificateBounds

private theorem cover_0 : scaledColumnCheck 52 77 0 26538351840 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 52 77 1 26538351840 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 52 77 2 26538351840 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 52 77 3 26538351840 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 52 77 4 26538351840 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 52 77 5 26538351840 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 52 77 6 26538351840 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 52 77 7 26538351840 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 52 77 8 26538351840 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 52 77 9 26538351840 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 52 77 10 26538351840 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 52 77 11 26538351840 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 52 77 12 26538351840 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 52 77 13 26538351840 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 52 77 14 26538351840 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 52 77 15 26538351840 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 52 77 16 26538351840 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 52 77 17 26538351840 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 52 77 18 26538351840 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 52 77 19 26538351840 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 52 77 20 26538351840 = true := by
  decide +kernel

theorem exactSample_52_77 :
    ramseyMaxGap ((52 : ℕ) : ℝ) 21 (((77 : ℕ) : ℝ)/10) =
      ((26538351840 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 52 77 (by decide) 26538351840 22580878320 (by decide) ?_ (by decide +kernel)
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
