import CertificateBounds

private theorem cover_0 : scaledColumnCheck 54 5 0 25470244800 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 54 5 1 25470244800 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 54 5 2 25470244800 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 54 5 3 25470244800 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 54 5 4 25470244800 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 54 5 5 25470244800 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 54 5 6 25470244800 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 54 5 7 25470244800 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 54 5 8 25470244800 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 54 5 9 25470244800 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 54 5 10 25470244800 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 54 5 11 25470244800 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 54 5 12 25470244800 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 54 5 13 25470244800 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 54 5 14 25470244800 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 54 5 15 25470244800 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 54 5 16 25470244800 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 54 5 17 25470244800 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 54 5 18 25470244800 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 54 5 19 25470244800 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 54 5 20 25470244800 = true := by
  decide +kernel

theorem exactSample_54_5 :
    ramseyMaxGap ((54 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((25470244800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 54 5 (by decide) 25470244800 32385553200 (by decide) ?_ (by decide +kernel)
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
