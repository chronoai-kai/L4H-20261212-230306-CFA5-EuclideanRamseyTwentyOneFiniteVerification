import CertificateBounds

private theorem cover_0 : scaledColumnCheck 23 37 0 12105213120 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 23 37 1 12105213120 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 23 37 2 12105213120 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 23 37 3 12105213120 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 23 37 4 12105213120 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 23 37 5 12105213120 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 23 37 6 12105213120 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 23 37 7 12105213120 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 23 37 8 12105213120 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 23 37 9 12105213120 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 23 37 10 12105213120 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 23 37 11 12105213120 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 23 37 12 12105213120 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 23 37 13 12105213120 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 23 37 14 12105213120 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 23 37 15 12105213120 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 23 37 16 12105213120 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 23 37 17 12105213120 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 23 37 18 12105213120 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 23 37 19 12105213120 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 23 37 20 12105213120 = true := by
  decide +kernel

theorem exactSample_23_37 :
    ramseyMaxGap ((23 : ℕ) : ℝ) 21 (((37 : ℕ) : ℝ)/10) =
      ((12105213120 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 23 37 (by decide) 12105213120 31892580720 (by decide) ?_ (by decide +kernel)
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
