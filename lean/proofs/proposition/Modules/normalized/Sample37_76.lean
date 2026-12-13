import NatCertificate

private theorem witnessPoints :
    intSortedPoints (37 * maximumGapScale : ℕ) 21
      (76 * (maximumGapScale / 10) : ℕ) 4035071040 =
      [0, 931170240, 6983776800, 7294166880, 7294166880, 27935107200, 41281880640, 45316951680, 52145533440, 52300728480, 54318264000, 54318264000, 57422164800, 58353335040, 64405941600, 72476083680, 74028034080, 77597520000, 81011810880, 82563761280, 85357272000] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 37 76 4035071040 = 20640940320 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 37 76 0 20640940320 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 37 76 1 20640940320 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 37 76 2 20640940320 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 37 76 3 20640940320 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 37 76 4 20640940320 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 37 76 5 20640940320 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 37 76 6 20640940320 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 37 76 7 20640940320 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 37 76 8 20640940320 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 37 76 9 20640940320 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 37 76 10 20640940320 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 37 76 11 20640940320 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 37 76 12 20640940320 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 37 76 13 20640940320 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 37 76 14 20640940320 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 37 76 15 20640940320 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 37 76 16 20640940320 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 37 76 17 20640940320 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 37 76 18 20640940320 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 37 76 19 20640940320 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 37 76 20 20640940320 = true := by
  decide +kernel

theorem exactSample_37_76 :
    ramseyMaxGap ((37 : ℕ) : ℝ) 21 (((76 : ℕ) : ℝ)/10) =
      ((20640940320 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 37 76 (by decide) 20640940320 4035071040 ?_ witnessGap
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
