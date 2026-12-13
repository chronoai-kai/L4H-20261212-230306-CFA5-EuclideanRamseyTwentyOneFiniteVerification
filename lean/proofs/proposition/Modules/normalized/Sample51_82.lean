import CertificateBounds

private theorem cover_0 : scaledColumnCheck 51 82 0 27003936960 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 51 82 1 27003936960 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 51 82 2 27003936960 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 51 82 3 27003936960 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 51 82 4 27003936960 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 51 82 5 27003936960 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 51 82 6 27003936960 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 51 82 7 27003936960 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 51 82 8 27003936960 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 51 82 9 27003936960 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 51 82 10 27003936960 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 51 82 11 27003936960 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 51 82 12 27003936960 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 51 82 13 27003936960 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 51 82 14 27003936960 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 51 82 15 27003936960 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 51 82 16 27003936960 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 51 82 17 27003936960 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 51 82 18 27003936960 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 51 82 19 27003936960 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 51 82 20 27003936960 = true := by
  decide +kernel

theorem exactSample_51_82 :
    ramseyMaxGap ((51 : ℕ) : ℝ) 21 (((82 : ℕ) : ℝ)/10) =
      ((27003936960 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 51 82 (by decide) 27003936960 71001730800 (by decide) ?_ (by decide +kernel)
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
