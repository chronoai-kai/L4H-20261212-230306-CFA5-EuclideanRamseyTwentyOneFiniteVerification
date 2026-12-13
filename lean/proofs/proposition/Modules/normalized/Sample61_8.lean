import CertificateBounds

private theorem cover_0 : scaledColumnCheck 61 8 0 29913843960 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 61 8 1 29913843960 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 61 8 2 29913843960 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 61 8 3 29913843960 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 61 8 4 29913843960 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 61 8 5 29913843960 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 61 8 6 29913843960 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 61 8 7 29913843960 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 61 8 8 29913843960 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 61 8 9 29913843960 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 61 8 10 29913843960 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 61 8 11 29913843960 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 61 8 12 29913843960 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 61 8 13 29913843960 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 61 8 14 29913843960 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 61 8 15 29913843960 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 61 8 16 29913843960 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 61 8 17 29913843960 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 61 8 18 29913843960 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 61 8 19 29913843960 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 61 8 20 29913843960 = true := by
  decide +kernel

theorem exactSample_61_8 :
    ramseyMaxGap ((61 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ)/10) =
      ((29913843960 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 61 8 (by decide) 29913843960 91603872360 (by decide) ?_ (by decide +kernel)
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
