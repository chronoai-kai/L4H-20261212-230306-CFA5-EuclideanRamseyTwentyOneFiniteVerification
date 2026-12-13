import CertificateBounds

private theorem cover_0 : scaledColumnCheck 61 11 0 32953080160 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 61 11 1 32953080160 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 61 11 2 32953080160 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 61 11 3 32953080160 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 61 11 4 32953080160 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 61 11 5 32953080160 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 61 11 6 32953080160 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 61 11 7 32953080160 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 61 11 8 32953080160 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 61 11 9 32953080160 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 61 11 10 32953080160 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 61 11 11 32953080160 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 61 11 12 32953080160 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 61 11 13 32953080160 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 61 11 14 32953080160 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 61 11 15 32953080160 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 61 11 16 32953080160 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 61 11 17 32953080160 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 61 11 18 32953080160 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 61 11 19 32953080160 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 61 11 20 32953080160 = true := by
  decide +kernel

theorem exactSample_61_11 :
    ramseyMaxGap ((61 : ℕ) : ℝ) 21 (((11 : ℕ) : ℝ)/10) =
      ((32953080160 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 61 11 (by decide) 32953080160 82900017200 (by decide) ?_ (by decide +kernel)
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
