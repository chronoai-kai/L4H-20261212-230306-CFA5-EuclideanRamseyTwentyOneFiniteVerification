import CertificateBounds

private theorem cover_0 : scaledColumnCheck 38 3 0 19554575040 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 38 3 1 19554575040 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 38 3 2 19554575040 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 38 3 3 19554575040 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 38 3 4 19554575040 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 38 3 5 19554575040 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 38 3 6 19554575040 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 38 3 7 19554575040 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 38 3 8 19554575040 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 38 3 9 19554575040 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 38 3 10 19554575040 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 38 3 11 19554575040 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 38 3 12 19554575040 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 38 3 13 19554575040 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 38 3 14 19554575040 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 38 3 15 19554575040 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 38 3 16 19554575040 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 38 3 17 19554575040 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 38 3 18 19554575040 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 38 3 19 19554575040 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 38 3 20 19554575040 = true := by
  decide +kernel

theorem exactSample_38_3 :
    ramseyMaxGap ((38 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ)/10) =
      ((19554575040 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 38 3 (by decide) 19554575040 30263032800 (by decide) ?_ (by decide +kernel)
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
