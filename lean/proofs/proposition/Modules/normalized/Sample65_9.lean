import CertificateBounds

private theorem cover_0 : scaledColumnCheck 65 9 0 33522128640 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 65 9 1 33522128640 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 65 9 2 33522128640 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 65 9 3 33522128640 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 65 9 4 33522128640 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 65 9 5 33522128640 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 65 9 6 33522128640 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 65 9 7 33522128640 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 65 9 8 33522128640 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 65 9 9 33522128640 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 65 9 10 33522128640 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 65 9 11 33522128640 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 65 9 12 33522128640 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 65 9 13 33522128640 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 65 9 14 33522128640 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 65 9 15 33522128640 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 65 9 16 33522128640 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 65 9 17 33522128640 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 65 9 18 33522128640 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 65 9 19 33522128640 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 65 9 20 33522128640 = true := by
  decide +kernel

theorem exactSample_65_9 :
    ramseyMaxGap ((65 : ℕ) : ℝ) 21 (((9 : ℕ) : ℝ)/10) =
      ((33522128640 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 65 9 (by decide) 33522128640 25374389040 (by decide) ?_ (by decide +kernel)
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
