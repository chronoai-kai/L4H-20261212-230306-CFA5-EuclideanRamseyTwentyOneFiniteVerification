import CertificateBounds

private theorem cover_0 : scaledColumnCheck 35 6 0 15985089120 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 35 6 1 15985089120 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 35 6 2 15985089120 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 35 6 3 15985089120 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 35 6 4 15985089120 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 35 6 5 15985089120 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 35 6 6 15985089120 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 35 6 7 15985089120 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 35 6 8 15985089120 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 35 6 9 15985089120 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 35 6 10 15985089120 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 35 6 11 15985089120 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 35 6 12 15985089120 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 35 6 13 15985089120 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 35 6 14 15985089120 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 35 6 15 15985089120 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 35 6 16 15985089120 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 35 6 17 15985089120 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 35 6 18 15985089120 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 35 6 19 15985089120 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 35 6 20 15985089120 = true := by
  decide +kernel

theorem exactSample_35_6 :
    ramseyMaxGap ((35 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ)/10) =
      ((15985089120 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 35 6 (by decide) 15985089120 37557199680 (by decide) ?_ (by decide +kernel)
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
