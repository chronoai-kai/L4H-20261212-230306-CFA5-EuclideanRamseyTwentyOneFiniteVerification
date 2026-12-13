import CertificateBounds

private theorem cover_0 : scaledColumnCheck 21 31 0 10475665200 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 21 31 1 10475665200 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 21 31 2 10475665200 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 21 31 3 10475665200 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 21 31 4 10475665200 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 21 31 5 10475665200 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 21 31 6 10475665200 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 21 31 7 10475665200 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 21 31 8 10475665200 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 21 31 9 10475665200 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 21 31 10 10475665200 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 21 31 11 10475665200 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 21 31 12 10475665200 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 21 31 13 10475665200 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 21 31 14 10475665200 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 21 31 15 10475665200 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 21 31 16 10475665200 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 21 31 17 10475665200 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 21 31 18 10475665200 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 21 31 19 10475665200 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 21 31 20 10475665200 = true := by
  decide +kernel

theorem exactSample_21_31 :
    ramseyMaxGap ((21 : ℕ) : ℝ) 21 (((31 : ℕ) : ℝ)/10) =
      ((10475665200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 21 31 (by decide) 10475665200 8846117280 (by decide) ?_ (by decide +kernel)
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
