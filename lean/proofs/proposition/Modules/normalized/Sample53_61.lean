import CertificateBounds

private theorem cover_0 : scaledColumnCheck 53 61 0 29398374720 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 53 61 1 29398374720 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 53 61 2 29398374720 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 53 61 3 29398374720 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 53 61 4 29398374720 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 53 61 5 29398374720 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 53 61 6 29398374720 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 53 61 7 29398374720 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 53 61 8 29398374720 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 53 61 9 29398374720 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 53 61 10 29398374720 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 53 61 11 29398374720 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 53 61 12 29398374720 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 53 61 13 29398374720 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 53 61 14 29398374720 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 53 61 15 29398374720 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 53 61 16 29398374720 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 53 61 17 29398374720 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 53 61 18 29398374720 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 53 61 19 29398374720 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 53 61 20 29398374720 = true := by
  decide +kernel

theorem exactSample_53_61 :
    ramseyMaxGap ((53 : ℕ) : ℝ) 21 (((61 : ℕ) : ℝ)/10) =
      ((29398374720 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 53 61 (by decide) 29398374720 74859436080 (by decide) ?_ (by decide +kernel)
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
