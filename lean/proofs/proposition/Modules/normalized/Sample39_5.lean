import CertificateBounds

private theorem cover_0 : scaledColumnCheck 39 5 0 19205386200 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 39 5 1 19205386200 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 39 5 2 19205386200 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 39 5 3 19205386200 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 39 5 4 19205386200 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 39 5 5 19205386200 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 39 5 6 19205386200 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 39 5 7 19205386200 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 39 5 8 19205386200 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 39 5 9 19205386200 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 39 5 10 19205386200 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 39 5 11 19205386200 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 39 5 12 19205386200 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 39 5 13 19205386200 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 39 5 14 19205386200 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 39 5 15 19205386200 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 39 5 16 19205386200 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 39 5 17 19205386200 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 39 5 18 19205386200 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 39 5 19 19205386200 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 39 5 20 19205386200 = true := by
  decide +kernel

theorem exactSample_39_5 :
    ramseyMaxGap ((39 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((19205386200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 39 5 (by decide) 19205386200 58780121400 (by decide) ?_ (by decide +kernel)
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
