import CertificateBounds

private theorem cover_0 : scaledColumnCheck 61 147 0 33987713760 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 61 147 1 33987713760 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 61 147 2 33987713760 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 61 147 3 33987713760 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 61 147 4 33987713760 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 61 147 5 33987713760 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 61 147 6 33987713760 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 61 147 7 33987713760 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 61 147 8 33987713760 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 61 147 9 33987713760 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 61 147 10 33987713760 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 61 147 11 33987713760 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 61 147 12 33987713760 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 61 147 13 33987713760 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 61 147 14 33987713760 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 61 147 15 33987713760 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 61 147 16 33987713760 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 61 147 17 33987713760 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 61 147 18 33987713760 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 61 147 19 33987713760 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 61 147 20 33987713760 = true := by
  decide +kernel

theorem exactSample_61_147 :
    ramseyMaxGap ((61 : ℕ) : ℝ) 21 (((147 : ℕ) : ℝ)/10) =
      ((33987713760 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 61 147 (by decide) 33987713760 90090720720 (by decide) ?_ (by decide +kernel)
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
