import NatCertificate

private theorem witnessPoints :
    intSortedPoints (60 * maximumGapScale : ℕ) 21
      (11 * (maximumGapScale / 10) : ℕ) 80779018320 =
      [0, 7449361920, 7449361920, 13967553600, 13967553600, 27935107200, 27935107200, 43299416160, 43299416160, 53542288800, 53542288800, 54939044160, 54939044160, 56335799520, 58663725120, 58663725120, 90789098400, 90789098400, 107550162720, 121517716320, 121517716320] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 60 11 80779018320 = 32125373280 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 60 11 0 32125373280 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 60 11 1 32125373280 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 60 11 2 32125373280 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 60 11 3 32125373280 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 60 11 4 32125373280 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 60 11 5 32125373280 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 60 11 6 32125373280 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 60 11 7 32125373280 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 60 11 8 32125373280 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 60 11 9 32125373280 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 60 11 10 32125373280 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 60 11 11 32125373280 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 60 11 12 32125373280 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 60 11 13 32125373280 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 60 11 14 32125373280 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 60 11 15 32125373280 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 60 11 16 32125373280 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 60 11 17 32125373280 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 60 11 18 32125373280 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 60 11 19 32125373280 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 60 11 20 32125373280 = true := by
  decide +kernel

theorem exactSample_60_11 :
    ramseyMaxGap ((60 : ℕ) : ℝ) 21 (((11 : ℕ) : ℝ)/10) =
      ((32125373280 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 60 11 (by decide) 32125373280 80779018320 ?_ witnessGap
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
