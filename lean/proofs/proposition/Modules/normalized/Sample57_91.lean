import CertificateBounds

private theorem cover_0 : scaledColumnCheck 57 91 0 29797447680 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 57 91 1 29797447680 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 57 91 2 29797447680 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 57 91 3 29797447680 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 57 91 4 29797447680 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 57 91 5 29797447680 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 57 91 6 29797447680 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 57 91 7 29797447680 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 57 91 8 29797447680 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 57 91 9 29797447680 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 57 91 10 29797447680 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 57 91 11 29797447680 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 57 91 12 29797447680 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 57 91 13 29797447680 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 57 91 14 29797447680 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 57 91 15 29797447680 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 57 91 16 29797447680 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 57 91 17 29797447680 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 57 91 18 29797447680 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 57 91 19 29797447680 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 57 91 20 29797447680 = true := by
  decide +kernel

theorem exactSample_57_91 :
    ramseyMaxGap ((57 : ℕ) : ℝ) 21 (((91 : ℕ) : ℝ)/10) =
      ((29797447680 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 57 91 (by decide) 29797447680 3841077240 (by decide) ?_ (by decide +kernel)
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
