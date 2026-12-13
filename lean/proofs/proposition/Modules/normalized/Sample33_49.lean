import CertificateBounds

private theorem cover_0 : scaledColumnCheck 33 49 0 18157819680 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 33 49 1 18157819680 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 33 49 2 18157819680 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 33 49 3 18157819680 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 33 49 4 18157819680 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 33 49 5 18157819680 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 33 49 6 18157819680 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 33 49 7 18157819680 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 33 49 8 18157819680 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 33 49 9 18157819680 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 33 49 10 18157819680 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 33 49 11 18157819680 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 33 49 12 18157819680 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 33 49 13 18157819680 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 33 49 14 18157819680 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 33 49 15 18157819680 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 33 49 16 18157819680 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 33 49 17 18157819680 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 33 49 18 18157819680 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 33 49 19 18157819680 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 33 49 20 18157819680 = true := by
  decide +kernel

theorem exactSample_33_49 :
    ramseyMaxGap ((33 : ℕ) : ℝ) 21 (((49 : ℕ) : ℝ)/10) =
      ((18157819680 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 33 49 (by decide) 18157819680 13734761040 (by decide) ?_ (by decide +kernel)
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
