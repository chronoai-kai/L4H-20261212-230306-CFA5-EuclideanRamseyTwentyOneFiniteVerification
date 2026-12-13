import CertificateBounds

private theorem cover_0 : scaledColumnCheck 27 40 0 13967553600 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 27 40 1 13967553600 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 27 40 2 13967553600 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 27 40 3 13967553600 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 27 40 4 13967553600 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 27 40 5 13967553600 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 27 40 6 13967553600 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 27 40 7 13967553600 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 27 40 8 13967553600 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 27 40 9 13967553600 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 27 40 10 13967553600 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 27 40 11 13967553600 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 27 40 12 13967553600 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 27 40 13 13967553600 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 27 40 14 13967553600 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 27 40 15 13967553600 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 27 40 16 13967553600 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 27 40 17 13967553600 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 27 40 18 13967553600 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 27 40 19 13967553600 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 27 40 20 13967553600 = true := by
  decide +kernel

theorem exactSample_27_40 :
    ramseyMaxGap ((27 : ℕ) : ℝ) 21 (((40 : ℕ) : ℝ)/10) =
      ((13967553600 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 27 40 (by decide) 13967553600 11639628000 (by decide) ?_ (by decide +kernel)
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
