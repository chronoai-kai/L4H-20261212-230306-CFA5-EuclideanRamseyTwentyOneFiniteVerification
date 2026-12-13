import CertificateBounds

private theorem cover_0 : scaledColumnCheck 29 4 0 14898723840 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 29 4 1 14898723840 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 29 4 2 14898723840 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 29 4 3 14898723840 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 29 4 4 14898723840 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 29 4 5 14898723840 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 29 4 6 14898723840 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 29 4 7 14898723840 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 29 4 8 14898723840 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 29 4 9 14898723840 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 29 4 10 14898723840 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 29 4 11 14898723840 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 29 4 12 14898723840 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 29 4 13 14898723840 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 29 4 14 14898723840 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 29 4 15 14898723840 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 29 4 16 14898723840 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 29 4 17 14898723840 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 29 4 18 14898723840 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 29 4 19 14898723840 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 29 4 20 14898723840 = true := by
  decide +kernel

theorem exactSample_29_4 :
    ramseyMaxGap ((29 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ)/10) =
      ((14898723840 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 29 4 (by decide) 14898723840 11406835440 (by decide) ?_ (by decide +kernel)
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
