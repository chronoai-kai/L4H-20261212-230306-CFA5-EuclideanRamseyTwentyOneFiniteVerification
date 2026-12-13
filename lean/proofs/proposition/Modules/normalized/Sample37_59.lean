import CertificateBounds

private theorem cover_0 : scaledColumnCheck 37 59 0 19864965120 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 37 59 1 19864965120 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 37 59 2 19864965120 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 37 59 3 19864965120 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 37 59 4 19864965120 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 37 59 5 19864965120 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 37 59 6 19864965120 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 37 59 7 19864965120 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 37 59 8 19864965120 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 37 59 9 19864965120 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 37 59 10 19864965120 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 37 59 11 19864965120 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 37 59 12 19864965120 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 37 59 13 19864965120 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 37 59 14 19864965120 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 37 59 15 19864965120 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 37 59 16 19864965120 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 37 59 17 19864965120 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 37 59 18 19864965120 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 37 59 19 19864965120 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 37 59 20 19864965120 = true := by
  decide +kernel

theorem exactSample_37_59 :
    ramseyMaxGap ((37 : ℕ) : ℝ) 21 (((59 : ℕ) : ℝ)/10) =
      ((19864965120 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 37 59 (by decide) 19864965120 2754711960 (by decide) ?_ (by decide +kernel)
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
