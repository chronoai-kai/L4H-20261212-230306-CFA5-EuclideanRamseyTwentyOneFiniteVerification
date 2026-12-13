import CertificateBounds

private theorem cover_0 : scaledColumnCheck 23 4 0 10501531040 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 23 4 1 10501531040 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 23 4 2 10501531040 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 23 4 3 10501531040 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 23 4 4 10501531040 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 23 4 5 10501531040 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 23 4 6 10501531040 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 23 4 7 10501531040 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 23 4 8 10501531040 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 23 4 9 10501531040 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 23 4 10 10501531040 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 23 4 11 10501531040 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 23 4 12 10501531040 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 23 4 13 10501531040 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 23 4 14 10501531040 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 23 4 15 10501531040 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 23 4 16 10501531040 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 23 4 17 10501531040 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 23 4 18 10501531040 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 23 4 19 10501531040 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 23 4 20 10501531040 = true := by
  decide +kernel

theorem exactSample_23_4 :
    ramseyMaxGap ((23 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ)/10) =
      ((10501531040 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 23 4 (by decide) 10501531040 31944312400 (by decide) ?_ (by decide +kernel)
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
