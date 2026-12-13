import CertificateBounds

private theorem cover_0 : scaledColumnCheck 61 10 0 30263032800 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 61 10 1 30263032800 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 61 10 2 30263032800 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 61 10 3 30263032800 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 61 10 4 30263032800 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 61 10 5 30263032800 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 61 10 6 30263032800 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 61 10 7 30263032800 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 61 10 8 30263032800 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 61 10 9 30263032800 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 61 10 10 30263032800 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 61 10 11 30263032800 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 61 10 12 30263032800 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 61 10 13 30263032800 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 61 10 14 30263032800 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 61 10 15 30263032800 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 61 10 16 30263032800 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 61 10 17 30263032800 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 61 10 18 30263032800 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 61 10 19 30263032800 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 61 10 20 30263032800 = true := by
  decide +kernel

theorem exactSample_61_10 :
    ramseyMaxGap ((61 : ℕ) : ℝ) 21 (((10 : ℕ) : ℝ)/10) =
      ((30263032800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 61 10 (by decide) 30263032800 24443218800 (by decide) ?_ (by decide +kernel)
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
