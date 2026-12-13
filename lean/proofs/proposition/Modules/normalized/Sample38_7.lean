import CertificateBounds

private theorem cover_0 : scaledColumnCheck 38 7 0 20020160160 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 38 7 1 20020160160 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 38 7 2 20020160160 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 38 7 3 20020160160 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 38 7 4 20020160160 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 38 7 5 20020160160 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 38 7 6 20020160160 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 38 7 7 20020160160 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 38 7 8 20020160160 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 38 7 9 20020160160 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 38 7 10 20020160160 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 38 7 11 20020160160 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 38 7 12 20020160160 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 38 7 13 20020160160 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 38 7 14 20020160160 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 38 7 15 20020160160 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 38 7 16 20020160160 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 38 7 17 20020160160 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 38 7 18 20020160160 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 38 7 19 20020160160 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 38 7 20 20020160160 = true := by
  decide +kernel

theorem exactSample_38_7 :
    ramseyMaxGap ((38 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((20020160160 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 38 7 (by decide) 20020160160 50981570640 (by decide) ?_ (by decide +kernel)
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
