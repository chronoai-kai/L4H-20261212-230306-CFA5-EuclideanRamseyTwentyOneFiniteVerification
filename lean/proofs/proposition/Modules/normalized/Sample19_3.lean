import CertificateBounds

private theorem cover_0 : scaledColumnCheck 19 3 0 10708457760 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 19 3 1 10708457760 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 19 3 2 10708457760 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 19 3 3 10708457760 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 19 3 4 10708457760 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 19 3 5 10708457760 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 19 3 6 10708457760 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 19 3 7 10708457760 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 19 3 8 10708457760 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 19 3 9 10708457760 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 19 3 10 10708457760 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 19 3 11 10708457760 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 19 3 12 10708457760 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 19 3 13 10708457760 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 19 3 14 10708457760 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 19 3 15 10708457760 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 19 3 16 10708457760 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 19 3 17 10708457760 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 19 3 18 10708457760 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 19 3 19 10708457760 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 19 3 20 10708457760 = true := by
  decide +kernel

theorem exactSample_19_3 :
    ramseyMaxGap ((19 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ)/10) =
      ((10708457760 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 19 3 (by decide) 10708457760 8147739600 (by decide) ?_ (by decide +kernel)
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
