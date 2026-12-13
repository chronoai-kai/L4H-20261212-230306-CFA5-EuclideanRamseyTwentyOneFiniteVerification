import CertificateBounds

private theorem cover_0 : scaledColumnCheck 59 71 0 31260715200 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 59 71 1 31260715200 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 59 71 2 31260715200 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 59 71 3 31260715200 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 59 71 4 31260715200 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 59 71 5 31260715200 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 59 71 6 31260715200 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 59 71 7 31260715200 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 59 71 8 31260715200 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 59 71 9 31260715200 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 59 71 10 31260715200 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 59 71 11 31260715200 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 59 71 12 31260715200 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 59 71 13 31260715200 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 59 71 14 31260715200 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 59 71 15 31260715200 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 59 71 16 31260715200 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 59 71 17 31260715200 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 59 71 18 31260715200 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 59 71 19 31260715200 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 59 71 20 31260715200 = true := by
  decide +kernel

theorem exactSample_59_71 :
    ramseyMaxGap ((59 : ℕ) : ℝ) 21 (((71 : ℕ) : ℝ)/10) =
      ((31260715200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 59 71 (by decide) 31260715200 5553765360 (by decide) ?_ (by decide +kernel)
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
