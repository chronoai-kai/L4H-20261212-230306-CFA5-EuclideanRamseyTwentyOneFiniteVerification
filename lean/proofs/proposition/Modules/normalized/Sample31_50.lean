import CertificateBounds

private theorem cover_0 : scaledColumnCheck 31 50 0 15829894080 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 31 50 1 15829894080 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 31 50 2 15829894080 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 31 50 3 15829894080 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 31 50 4 15829894080 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 31 50 5 15829894080 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 31 50 6 15829894080 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 31 50 7 15829894080 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 31 50 8 15829894080 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 31 50 9 15829894080 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 31 50 10 15829894080 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 31 50 11 15829894080 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 31 50 12 15829894080 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 31 50 13 15829894080 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 31 50 14 15829894080 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 31 50 15 15829894080 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 31 50 16 15829894080 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 31 50 17 15829894080 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 31 50 18 15829894080 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 31 50 19 15829894080 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 31 50 20 15829894080 = true := by
  decide +kernel

theorem exactSample_31_50 :
    ramseyMaxGap ((31 : ℕ) : ℝ) 21 (((50 : ℕ) : ℝ)/10) =
      ((15829894080 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 31 50 (by decide) 15829894080 18856197360 (by decide) ?_ (by decide +kernel)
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
