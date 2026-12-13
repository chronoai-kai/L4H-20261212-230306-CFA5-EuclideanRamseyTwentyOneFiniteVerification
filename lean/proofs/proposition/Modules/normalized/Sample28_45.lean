import CertificateBounds

private theorem cover_0 : scaledColumnCheck 28 45 0 14898723840 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 28 45 1 14898723840 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 28 45 2 14898723840 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 28 45 3 14898723840 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 28 45 4 14898723840 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 28 45 5 14898723840 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 28 45 6 14898723840 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 28 45 7 14898723840 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 28 45 8 14898723840 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 28 45 9 14898723840 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 28 45 10 14898723840 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 28 45 11 14898723840 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 28 45 12 14898723840 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 28 45 13 14898723840 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 28 45 14 14898723840 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 28 45 15 14898723840 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 28 45 16 14898723840 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 28 45 17 14898723840 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 28 45 18 14898723840 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 28 45 19 14898723840 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 28 45 20 14898723840 = true := by
  decide +kernel

theorem exactSample_28_45 :
    ramseyMaxGap ((28 : ℕ) : ℝ) 21 (((45 : ℕ) : ℝ)/10) =
      ((14898723840 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 28 45 (by decide) 14898723840 39109150080 (by decide) ?_ (by decide +kernel)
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
