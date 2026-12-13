import CertificateBounds

private theorem cover_0 : scaledColumnCheck 41 47 0 22215061440 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 41 47 1 22215061440 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 41 47 2 22215061440 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 41 47 3 22215061440 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 41 47 4 22215061440 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 41 47 5 22215061440 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 41 47 6 22215061440 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 41 47 7 22215061440 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 41 47 8 22215061440 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 41 47 9 22215061440 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 41 47 10 22215061440 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 41 47 11 22215061440 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 41 47 12 22215061440 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 41 47 13 22215061440 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 41 47 14 22215061440 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 41 47 15 22215061440 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 41 47 16 22215061440 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 41 47 17 22215061440 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 41 47 18 22215061440 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 41 47 19 22215061440 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 41 47 20 22215061440 = true := by
  decide +kernel

theorem exactSample_41_47 :
    ramseyMaxGap ((41 : ℕ) : ℝ) 21 (((47 : ℕ) : ℝ)/10) =
      ((22215061440 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 41 47 (by decide) 22215061440 59096054160 (by decide) ?_ (by decide +kernel)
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
