import CertificateBounds

private theorem cover_0 : scaledColumnCheck 60 23 0 32590958400 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 60 23 1 32590958400 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 60 23 2 32590958400 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 60 23 3 32590958400 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 60 23 4 32590958400 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 60 23 5 32590958400 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 60 23 6 32590958400 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 60 23 7 32590958400 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 60 23 8 32590958400 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 60 23 9 32590958400 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 60 23 10 32590958400 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 60 23 11 32590958400 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 60 23 12 32590958400 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 60 23 13 32590958400 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 60 23 14 32590958400 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 60 23 15 32590958400 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 60 23 16 32590958400 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 60 23 17 32590958400 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 60 23 18 32590958400 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 60 23 19 32590958400 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 60 23 20 32590958400 = true := by
  decide +kernel

theorem exactSample_60_23 :
    ramseyMaxGap ((60 : ℕ) : ℝ) 21 (((23 : ℕ) : ℝ)/10) =
      ((32590958400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 60 23 (by decide) 32590958400 16528271760 (by decide) ?_ (by decide +kernel)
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
