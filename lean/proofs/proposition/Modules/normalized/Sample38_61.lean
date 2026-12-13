import CertificateBounds

private theorem cover_0 : scaledColumnCheck 38 61 0 20485745280 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 38 61 1 20485745280 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 38 61 2 20485745280 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 38 61 3 20485745280 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 38 61 4 20485745280 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 38 61 5 20485745280 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 38 61 6 20485745280 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 38 61 7 20485745280 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 38 61 8 20485745280 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 38 61 9 20485745280 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 38 61 10 20485745280 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 38 61 11 20485745280 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 38 61 12 20485745280 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 38 61 13 20485745280 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 38 61 14 20485745280 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 38 61 15 20485745280 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 38 61 16 20485745280 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 38 61 17 20485745280 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 38 61 18 20485745280 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 38 61 19 20485745280 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 38 61 20 20485745280 = true := by
  decide +kernel

theorem exactSample_38_61 :
    ramseyMaxGap ((38 : ℕ) : ℝ) 21 (((61 : ℕ) : ℝ)/10) =
      ((20485745280 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 38 61 (by decide) 20485745280 53542288800 (by decide) ?_ (by decide +kernel)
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
