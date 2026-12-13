import CertificateBounds

private theorem cover_0 : scaledColumnCheck 61 98 0 32590958400 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 61 98 1 32590958400 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 61 98 2 32590958400 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 61 98 3 32590958400 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 61 98 4 32590958400 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 61 98 5 32590958400 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 61 98 6 32590958400 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 61 98 7 32590958400 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 61 98 8 32590958400 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 61 98 9 32590958400 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 61 98 10 32590958400 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 61 98 11 32590958400 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 61 98 12 32590958400 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 61 98 13 32590958400 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 61 98 14 32590958400 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 61 98 15 32590958400 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 61 98 16 32590958400 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 61 98 17 32590958400 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 61 98 18 32590958400 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 61 98 19 32590958400 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 61 98 20 32590958400 = true := by
  decide +kernel

theorem exactSample_61_98 :
    ramseyMaxGap ((61 : ℕ) : ℝ) 21 (((98 : ℕ) : ℝ)/10) =
      ((32590958400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 61 98 (by decide) 32590958400 85434869520 (by decide) ?_ (by decide +kernel)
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
