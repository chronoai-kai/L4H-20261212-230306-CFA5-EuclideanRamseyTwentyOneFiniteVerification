import CertificateBounds

private theorem cover_0 : scaledColumnCheck 61 70 0 33256080000 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 61 70 1 33256080000 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 61 70 2 33256080000 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 61 70 3 33256080000 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 61 70 4 33256080000 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 61 70 5 33256080000 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 61 70 6 33256080000 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 61 70 7 33256080000 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 61 70 8 33256080000 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 61 70 9 33256080000 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 61 70 10 33256080000 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 61 70 11 33256080000 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 61 70 12 33256080000 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 61 70 13 33256080000 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 61 70 14 33256080000 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 61 70 15 33256080000 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 61 70 16 33256080000 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 61 70 17 33256080000 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 61 70 18 33256080000 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 61 70 19 33256080000 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 61 70 20 33256080000 = true := by
  decide +kernel

theorem exactSample_61_70 :
    ramseyMaxGap ((61 : ℕ) : ℝ) 21 (((70 : ℕ) : ℝ)/10) =
      ((33256080000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 61 70 (by decide) 33256080000 87463490400 (by decide) ?_ (by decide +kernel)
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
