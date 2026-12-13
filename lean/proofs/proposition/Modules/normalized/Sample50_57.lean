import CertificateBounds

private theorem cover_0 : scaledColumnCheck 50 57 0 27702314640 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 50 57 1 27702314640 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 50 57 2 27702314640 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 50 57 3 27702314640 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 50 57 4 27702314640 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 50 57 5 27702314640 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 50 57 6 27702314640 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 50 57 7 27702314640 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 50 57 8 27702314640 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 50 57 9 27702314640 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 50 57 10 27702314640 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 50 57 11 27702314640 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 50 57 12 27702314640 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 50 57 13 27702314640 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 50 57 14 27702314640 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 50 57 15 27702314640 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 50 57 16 27702314640 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 50 57 17 27702314640 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 50 57 18 27702314640 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 50 57 19 27702314640 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 50 57 20 27702314640 = true := by
  decide +kernel

theorem exactSample_50_57 :
    ramseyMaxGap ((50 : ℕ) : ℝ) 21 (((57 : ℕ) : ℝ)/10) =
      ((27702314640 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 50 57 (by decide) 27702314640 83805321600 (by decide) ?_ (by decide +kernel)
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
