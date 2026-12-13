import CertificateBounds

private theorem cover_0 : scaledColumnCheck 45 52 0 25540669440 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 45 52 1 25540669440 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 45 52 2 25540669440 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 45 52 3 25540669440 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 45 52 4 25540669440 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 45 52 5 25540669440 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 45 52 6 25540669440 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 45 52 7 25540669440 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 45 52 8 25540669440 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 45 52 9 25540669440 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 45 52 10 25540669440 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 45 52 11 25540669440 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 45 52 12 25540669440 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 45 52 13 25540669440 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 45 52 14 25540669440 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 45 52 15 25540669440 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 45 52 16 25540669440 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 45 52 17 25540669440 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 45 52 18 25540669440 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 45 52 19 25540669440 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 45 52 20 25540669440 = true := by
  decide +kernel

theorem exactSample_45_52 :
    ramseyMaxGap ((45 : ℕ) : ℝ) 21 (((52 : ℕ) : ℝ)/10) =
      ((25540669440 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 45 52 (by decide) 25540669440 1529779680 (by decide) ?_ (by decide +kernel)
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
