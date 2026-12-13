import CertificateBounds

private theorem cover_0 : scaledColumnCheck 48 7 0 25141596480 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 48 7 1 25141596480 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 48 7 2 25141596480 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 48 7 3 25141596480 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 48 7 4 25141596480 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 48 7 5 25141596480 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 48 7 6 25141596480 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 48 7 7 25141596480 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 48 7 8 25141596480 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 48 7 9 25141596480 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 48 7 10 25141596480 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 48 7 11 25141596480 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 48 7 12 25141596480 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 48 7 13 25141596480 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 48 7 14 25141596480 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 48 7 15 25141596480 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 48 7 16 25141596480 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 48 7 17 25141596480 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 48 7 18 25141596480 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 48 7 19 25141596480 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 48 7 20 25141596480 = true := by
  decide +kernel

theorem exactSample_48_7 :
    ramseyMaxGap ((48 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((25141596480 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 48 7 (by decide) 25141596480 23279256000 (by decide) ?_ (by decide +kernel)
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
