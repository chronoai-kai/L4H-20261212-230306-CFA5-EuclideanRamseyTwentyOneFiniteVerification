import CertificateBounds

private theorem cover_0 : scaledColumnCheck 12 29 0 6285399120 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 12 29 1 6285399120 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 12 29 2 6285399120 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 12 29 3 6285399120 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 12 29 4 6285399120 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 12 29 5 6285399120 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 12 29 6 6285399120 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 12 29 7 6285399120 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 12 29 8 6285399120 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 12 29 9 6285399120 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 12 29 10 6285399120 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 12 29 11 6285399120 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 12 29 12 6285399120 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 12 29 13 6285399120 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 12 29 14 6285399120 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 12 29 15 6285399120 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 12 29 16 6285399120 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 12 29 17 6285399120 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 12 29 18 6285399120 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 12 29 19 6285399120 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 12 29 20 6285399120 = true := by
  decide +kernel

theorem exactSample_12_29 :
    ramseyMaxGap ((12 : ℕ) : ℝ) 21 (((29 : ℕ) : ℝ)/10) =
      ((6285399120 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 12 29 (by decide) 6285399120 3724680960 (by decide) ?_ (by decide +kernel)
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
