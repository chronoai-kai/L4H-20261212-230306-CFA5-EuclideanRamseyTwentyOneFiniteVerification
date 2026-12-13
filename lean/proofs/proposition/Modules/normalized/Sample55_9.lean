import CertificateBounds

private theorem cover_0 : scaledColumnCheck 55 9 0 27469522080 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 55 9 1 27469522080 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 55 9 2 27469522080 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 55 9 3 27469522080 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 55 9 4 27469522080 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 55 9 5 27469522080 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 55 9 6 27469522080 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 55 9 7 27469522080 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 55 9 8 27469522080 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 55 9 9 27469522080 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 55 9 10 27469522080 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 55 9 11 27469522080 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 55 9 12 27469522080 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 55 9 13 27469522080 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 55 9 14 27469522080 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 55 9 15 27469522080 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 55 9 16 27469522080 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 55 9 17 27469522080 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 55 9 18 27469522080 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 55 9 19 27469522080 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 55 9 20 27469522080 = true := by
  decide +kernel

theorem exactSample_55_9 :
    ramseyMaxGap ((55 : ℕ) : ℝ) 21 (((9 : ℕ) : ℝ)/10) =
      ((27469522080 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 55 9 (by decide) 27469522080 22115293200 (by decide) ?_ (by decide +kernel)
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
