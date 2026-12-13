import CertificateBounds

private theorem cover_0 : scaledColumnCheck 23 2 0 10475665200 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 23 2 1 10475665200 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 23 2 2 10475665200 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 23 2 3 10475665200 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 23 2 4 10475665200 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 23 2 5 10475665200 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 23 2 6 10475665200 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 23 2 7 10475665200 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 23 2 8 10475665200 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 23 2 9 10475665200 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 23 2 10 10475665200 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 23 2 11 10475665200 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 23 2 12 10475665200 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 23 2 13 10475665200 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 23 2 14 10475665200 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 23 2 15 10475665200 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 23 2 16 10475665200 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 23 2 17 10475665200 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 23 2 18 10475665200 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 23 2 19 10475665200 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 23 2 20 10475665200 = true := by
  decide +kernel

theorem exactSample_23_2 :
    ramseyMaxGap ((23 : ℕ) : ℝ) 21 (((2 : ℕ) : ℝ)/10) =
      ((10475665200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 23 2 (by decide) 10475665200 13734761040 (by decide) ?_ (by decide +kernel)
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
