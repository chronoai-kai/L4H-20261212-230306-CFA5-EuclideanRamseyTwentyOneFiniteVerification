import CertificateBounds

private theorem cover_0 : scaledColumnCheck 46 5 0 24443218800 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 46 5 1 24443218800 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 46 5 2 24443218800 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 46 5 3 24443218800 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 46 5 4 24443218800 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 46 5 5 24443218800 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 46 5 6 24443218800 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 46 5 7 24443218800 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 46 5 8 24443218800 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 46 5 9 24443218800 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 46 5 10 24443218800 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 46 5 11 24443218800 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 46 5 12 24443218800 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 46 5 13 24443218800 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 46 5 14 24443218800 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 46 5 15 24443218800 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 46 5 16 24443218800 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 46 5 17 24443218800 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 46 5 18 24443218800 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 46 5 19 24443218800 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 46 5 20 24443218800 = true := by
  decide +kernel

theorem exactSample_46_5 :
    ramseyMaxGap ((46 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((24443218800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 46 5 (by decide) 24443218800 30263032800 (by decide) ?_ (by decide +kernel)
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
