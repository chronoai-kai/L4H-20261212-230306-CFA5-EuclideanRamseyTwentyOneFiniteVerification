import CertificateBounds

private theorem cover_0 : scaledColumnCheck 64 77 0 34087482000 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 64 77 1 34087482000 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 64 77 2 34087482000 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 64 77 3 34087482000 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 64 77 4 34087482000 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 64 77 5 34087482000 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 64 77 6 34087482000 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 64 77 7 34087482000 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 64 77 8 34087482000 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 64 77 9 34087482000 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 64 77 10 34087482000 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 64 77 11 34087482000 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 64 77 12 34087482000 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 64 77 13 34087482000 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 64 77 14 34087482000 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 64 77 15 34087482000 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 64 77 16 34087482000 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 64 77 17 34087482000 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 64 77 18 34087482000 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 64 77 19 34087482000 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 64 77 20 34087482000 = true := by
  decide +kernel

theorem exactSample_64_77 :
    ramseyMaxGap ((64 : ℕ) : ℝ) 21 (((77 : ℕ) : ℝ)/10) =
      ((34087482000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 64 77 (by decide) 34087482000 6119118720 (by decide) ?_ (by decide +kernel)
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
