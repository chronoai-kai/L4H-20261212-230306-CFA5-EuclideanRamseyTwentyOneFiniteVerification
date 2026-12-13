import CertificateBounds

private theorem cover_0 : scaledColumnCheck 42 67 0 22348085760 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 42 67 1 22348085760 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 42 67 2 22348085760 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 42 67 3 22348085760 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 42 67 4 22348085760 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 42 67 5 22348085760 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 42 67 6 22348085760 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 42 67 7 22348085760 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 42 67 8 22348085760 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 42 67 9 22348085760 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 42 67 10 22348085760 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 42 67 11 22348085760 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 42 67 12 22348085760 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 42 67 13 22348085760 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 42 67 14 22348085760 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 42 67 15 22348085760 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 42 67 16 22348085760 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 42 67 17 22348085760 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 42 67 18 22348085760 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 42 67 19 22348085760 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 42 67 20 22348085760 = true := by
  decide +kernel

theorem exactSample_42_67 :
    ramseyMaxGap ((42 : ℕ) : ℝ) 21 (((67 : ℕ) : ℝ)/10) =
      ((22348085760 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 42 67 (by decide) 22348085760 3026303280 (by decide) ?_ (by decide +kernel)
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
