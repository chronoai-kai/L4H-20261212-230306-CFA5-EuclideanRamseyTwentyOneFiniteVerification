import CertificateBounds

private theorem cover_0 : scaledColumnCheck 64 103 0 33522128640 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 64 103 1 33522128640 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 64 103 2 33522128640 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 64 103 3 33522128640 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 64 103 4 33522128640 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 64 103 5 33522128640 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 64 103 6 33522128640 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 64 103 7 33522128640 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 64 103 8 33522128640 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 64 103 9 33522128640 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 64 103 10 33522128640 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 64 103 11 33522128640 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 64 103 12 33522128640 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 64 103 13 33522128640 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 64 103 14 33522128640 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 64 103 15 33522128640 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 64 103 16 33522128640 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 64 103 17 33522128640 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 64 103 18 33522128640 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 64 103 19 33522128640 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 64 103 20 33522128640 = true := by
  decide +kernel

theorem exactSample_64_103 :
    ramseyMaxGap ((64 : ℕ) : ℝ) 21 (((103 : ℕ) : ℝ)/10) =
      ((33522128640 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 64 103 (by decide) 33522128640 88461172800 (by decide) ?_ (by decide +kernel)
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
