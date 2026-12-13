import CertificateBounds

private theorem cover_0 : scaledColumnCheck 65 12 0 33987713760 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 65 12 1 33987713760 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 65 12 2 33987713760 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 65 12 3 33987713760 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 65 12 4 33987713760 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 65 12 5 33987713760 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 65 12 6 33987713760 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 65 12 7 33987713760 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 65 12 8 33987713760 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 65 12 9 33987713760 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 65 12 10 33987713760 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 65 12 11 33987713760 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 65 12 12 33987713760 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 65 12 13 33987713760 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 65 12 14 33987713760 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 65 12 15 33987713760 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 65 12 16 33987713760 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 65 12 17 33987713760 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 65 12 18 33987713760 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 65 12 19 33987713760 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 65 12 20 33987713760 = true := by
  decide +kernel

theorem exactSample_65_12 :
    ramseyMaxGap ((65 : ℕ) : ℝ) 21 (((12 : ℕ) : ℝ)/10) =
      ((33987713760 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 65 12 (by decide) 33987713760 87064417440 (by decide) ?_ (by decide +kernel)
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
