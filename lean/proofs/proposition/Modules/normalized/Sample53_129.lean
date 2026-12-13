import CertificateBounds

private theorem cover_0 : scaledColumnCheck 53 129 0 29331862560 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 53 129 1 29331862560 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 53 129 2 29331862560 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 53 129 3 29331862560 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 53 129 4 29331862560 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 53 129 5 29331862560 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 53 129 6 29331862560 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 53 129 7 29331862560 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 53 129 8 29331862560 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 53 129 9 29331862560 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 53 129 10 29331862560 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 53 129 11 29331862560 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 53 129 12 29331862560 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 53 129 13 29331862560 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 53 129 14 29331862560 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 53 129 15 29331862560 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 53 129 16 29331862560 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 53 129 17 29331862560 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 53 129 18 29331862560 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 53 129 19 29331862560 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 53 129 20 29331862560 = true := by
  decide +kernel

theorem exactSample_53_129 :
    ramseyMaxGap ((53 : ℕ) : ℝ) 21 (((129 : ℕ) : ℝ)/10) =
      ((29331862560 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 53 129 (by decide) 29331862560 16295479200 (by decide) ?_ (by decide +kernel)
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
