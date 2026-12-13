import CertificateBounds

private theorem cover_0 : scaledColumnCheck 49 59 0 25607181600 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 49 59 1 25607181600 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 49 59 2 25607181600 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 49 59 3 25607181600 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 49 59 4 25607181600 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 49 59 5 25607181600 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 49 59 6 25607181600 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 49 59 7 25607181600 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 49 59 8 25607181600 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 49 59 9 25607181600 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 49 59 10 25607181600 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 49 59 11 25607181600 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 49 59 12 25607181600 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 49 59 13 25607181600 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 49 59 14 25607181600 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 49 59 15 25607181600 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 49 59 16 25607181600 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 49 59 17 25607181600 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 49 59 18 25607181600 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 49 59 19 25607181600 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 49 59 20 25607181600 = true := by
  decide +kernel

theorem exactSample_49_59 :
    ramseyMaxGap ((49 : ℕ) : ℝ) 21 (((59 : ℕ) : ℝ)/10) =
      ((25607181600 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 49 59 (by decide) 25607181600 4423058640 (by decide) ?_ (by decide +kernel)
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
