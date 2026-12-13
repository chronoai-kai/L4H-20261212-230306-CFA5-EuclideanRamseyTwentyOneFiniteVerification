import NatCertificate

private theorem witnessPoints :
    intSortedPoints (5 * maximumGapScale : ℕ) 21
      (8 * (maximumGapScale / 10) : ℕ) 3491888400 =
      [0, 0, 0, 698377680, 698377680, 2793510720, 2793510720, 3957473520, 3957473520, 4190266080, 4190266080, 5121436320, 5121436320, 5819814000, 5819814000, 6285399120, 6285399120, 7682154480, 7682154480, 8846117280, 8846117280] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 5 8 3491888400 = 2793510720 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 5 8 0 2793510720 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 5 8 1 2793510720 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 5 8 2 2793510720 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 5 8 3 2793510720 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 5 8 4 2793510720 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 5 8 5 2793510720 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 5 8 6 2793510720 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 5 8 7 2793510720 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 5 8 8 2793510720 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 5 8 9 2793510720 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 5 8 10 2793510720 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 5 8 11 2793510720 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 5 8 12 2793510720 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 5 8 13 2793510720 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 5 8 14 2793510720 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 5 8 15 2793510720 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 5 8 16 2793510720 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 5 8 17 2793510720 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 5 8 18 2793510720 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 5 8 19 2793510720 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 5 8 20 2793510720 = true := by
  decide +kernel

theorem exactSample_5_8 :
    ramseyMaxGap ((5 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ)/10) =
      ((2793510720 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 5 8 (by decide) 2793510720 3491888400 ?_ witnessGap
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
