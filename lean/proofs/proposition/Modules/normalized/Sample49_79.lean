import CertificateBounds

private theorem cover_0 : scaledColumnCheck 49 79 0 25141596480 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 49 79 1 25141596480 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 49 79 2 25141596480 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 49 79 3 25141596480 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 49 79 4 25141596480 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 49 79 5 25141596480 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 49 79 6 25141596480 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 49 79 7 25141596480 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 49 79 8 25141596480 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 49 79 9 25141596480 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 49 79 10 25141596480 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 49 79 11 25141596480 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 49 79 12 25141596480 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 49 79 13 25141596480 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 49 79 14 25141596480 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 49 79 15 25141596480 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 49 79 16 25141596480 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 49 79 17 25141596480 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 49 79 18 25141596480 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 49 79 19 25141596480 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 49 79 20 25141596480 = true := by
  decide +kernel

theorem exactSample_49_79 :
    ramseyMaxGap ((49 : ℕ) : ℝ) 21 (((79 : ℕ) : ℝ)/10) =
      ((25141596480 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 49 79 (by decide) 25141596480 30030240240 (by decide) ?_ (by decide +kernel)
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
