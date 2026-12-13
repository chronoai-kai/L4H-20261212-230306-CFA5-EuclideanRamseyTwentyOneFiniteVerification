import NatCertificate

private theorem witnessPoints :
    intSortedPoints (29 * maximumGapScale : ℕ) 21
      (43 * (maximumGapScale / 10) : ℕ) 12338005680 =
      [0, 0, 2327925600, 2793510720, 2793510720, 3259095840, 3259095840, 7914947040, 7914947040, 23279256000, 23279256000, 25607181600, 25607181600, 30728617920, 30728617920, 38177979840, 38177979840, 45161756640, 45161756640, 60526065600, 60526065600] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 29 43 12338005680 = 15364308960 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 29 43 0 15364308960 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 29 43 1 15364308960 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 29 43 2 15364308960 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 29 43 3 15364308960 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 29 43 4 15364308960 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 29 43 5 15364308960 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 29 43 6 15364308960 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 29 43 7 15364308960 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 29 43 8 15364308960 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 29 43 9 15364308960 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 29 43 10 15364308960 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 29 43 11 15364308960 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 29 43 12 15364308960 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 29 43 13 15364308960 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 29 43 14 15364308960 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 29 43 15 15364308960 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 29 43 16 15364308960 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 29 43 17 15364308960 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 29 43 18 15364308960 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 29 43 19 15364308960 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 29 43 20 15364308960 = true := by
  decide +kernel

theorem exactSample_29_43 :
    ramseyMaxGap ((29 : ℕ) : ℝ) 21 (((43 : ℕ) : ℝ)/10) =
      ((15364308960 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 29 43 (by decide) 15364308960 12338005680 ?_ witnessGap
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
