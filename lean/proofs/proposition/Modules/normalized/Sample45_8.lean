import CertificateBounds

private theorem cover_0 : scaledColumnCheck 45 8 0 22813670880 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 45 8 1 22813670880 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 45 8 2 22813670880 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 45 8 3 22813670880 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 45 8 4 22813670880 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 45 8 5 22813670880 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 45 8 6 22813670880 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 45 8 7 22813670880 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 45 8 8 22813670880 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 45 8 9 22813670880 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 45 8 10 22813670880 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 45 8 11 22813670880 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 45 8 12 22813670880 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 45 8 13 22813670880 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 45 8 14 22813670880 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 45 8 15 22813670880 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 45 8 16 22813670880 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 45 8 17 22813670880 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 45 8 18 22813670880 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 45 8 19 22813670880 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 45 8 20 22813670880 = true := by
  decide +kernel

theorem exactSample_45_8 :
    ramseyMaxGap ((45 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ)/10) =
      ((22813670880 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 45 8 (by decide) 22813670880 61690028400 (by decide) ?_ (by decide +kernel)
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
