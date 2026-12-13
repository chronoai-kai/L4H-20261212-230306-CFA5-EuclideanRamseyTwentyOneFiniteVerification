import CertificateBounds

private theorem cover_0 : scaledColumnCheck 49 118 0 27702314640 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 49 118 1 27702314640 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 49 118 2 27702314640 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 49 118 3 27702314640 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 49 118 4 27702314640 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 49 118 5 27702314640 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 49 118 6 27702314640 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 49 118 7 27702314640 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 49 118 8 27702314640 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 49 118 9 27702314640 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 49 118 10 27702314640 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 49 118 11 27702314640 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 49 118 12 27702314640 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 49 118 13 27702314640 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 49 118 14 27702314640 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 49 118 15 27702314640 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 49 118 16 27702314640 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 49 118 17 27702314640 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 49 118 18 27702314640 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 49 118 19 27702314640 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 49 118 20 27702314640 = true := by
  decide +kernel

theorem exactSample_49_118 :
    ramseyMaxGap ((49 : ℕ) : ℝ) 21 (((118 : ℕ) : ℝ)/10) =
      ((27702314640 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 49 118 (by decide) 27702314640 72864071280 (by decide) ?_ (by decide +kernel)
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
