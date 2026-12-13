import CertificateBounds

private theorem cover_0 : scaledColumnCheck 53 9 0 24365621280 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 53 9 1 24365621280 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 53 9 2 24365621280 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 53 9 3 24365621280 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 53 9 4 24365621280 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 53 9 5 24365621280 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 53 9 6 24365621280 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 53 9 7 24365621280 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 53 9 8 24365621280 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 53 9 9 24365621280 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 53 9 10 24365621280 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 53 9 11 24365621280 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 53 9 12 24365621280 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 53 9 13 24365621280 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 53 9 14 24365621280 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 53 9 15 24365621280 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 53 9 16 24365621280 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 53 9 17 24365621280 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 53 9 18 24365621280 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 53 9 19 24365621280 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 53 9 20 24365621280 = true := by
  decide +kernel

theorem exactSample_53_9 :
    ramseyMaxGap ((53 : ℕ) : ℝ) 21 (((9 : ℕ) : ℝ)/10) =
      ((24365621280 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 53 9 (by decide) 24365621280 57111774720 (by decide) ?_ (by decide +kernel)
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
