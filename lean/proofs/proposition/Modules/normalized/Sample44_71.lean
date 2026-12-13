import CertificateBounds

private theorem cover_0 : scaledColumnCheck 44 71 0 22348085760 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 44 71 1 22348085760 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 44 71 2 22348085760 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 44 71 3 22348085760 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 44 71 4 22348085760 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 44 71 5 22348085760 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 44 71 6 22348085760 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 44 71 7 22348085760 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 44 71 8 22348085760 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 44 71 9 22348085760 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 44 71 10 22348085760 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 44 71 11 22348085760 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 44 71 12 22348085760 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 44 71 13 22348085760 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 44 71 14 22348085760 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 44 71 15 22348085760 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 44 71 16 22348085760 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 44 71 17 22348085760 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 44 71 18 22348085760 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 44 71 19 22348085760 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 44 71 20 22348085760 = true := by
  decide +kernel

theorem exactSample_44_71 :
    ramseyMaxGap ((44 : ℕ) : ℝ) 21 (((71 : ℕ) : ℝ)/10) =
      ((22348085760 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 44 71 (by decide) 22348085760 26538351840 (by decide) ?_ (by decide +kernel)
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
