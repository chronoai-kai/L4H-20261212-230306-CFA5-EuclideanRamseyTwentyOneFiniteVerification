import CertificateBounds

private theorem cover_0 : scaledColumnCheck 48 71 0 23744841120 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 48 71 1 23744841120 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 48 71 2 23744841120 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 48 71 3 23744841120 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 48 71 4 23744841120 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 48 71 5 23744841120 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 48 71 6 23744841120 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 48 71 7 23744841120 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 48 71 8 23744841120 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 48 71 9 23744841120 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 48 71 10 23744841120 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 48 71 11 23744841120 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 48 71 12 23744841120 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 48 71 13 23744841120 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 48 71 14 23744841120 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 48 71 15 23744841120 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 48 71 16 23744841120 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 48 71 17 23744841120 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 48 71 18 23744841120 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 48 71 19 23744841120 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 48 71 20 23744841120 = true := by
  decide +kernel

theorem exactSample_48_71 :
    ramseyMaxGap ((48 : ℕ) : ℝ) 21 (((71 : ℕ) : ℝ)/10) =
      ((23744841120 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 48 71 (by decide) 23744841120 21184122960 (by decide) ?_ (by decide +kernel)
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
