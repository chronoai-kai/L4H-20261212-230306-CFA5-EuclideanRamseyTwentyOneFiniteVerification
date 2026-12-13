import NatCertificate

private theorem witnessPoints :
    intSortedPoints (34 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 16295479200 =
      [0, 0, 18623404800, 18623404800, 19787367600, 19787367600, 32590958400, 32590958400, 37246809600, 41902660800, 41902660800, 47722474800, 47722474800, 61690028400, 61690028400, 66345879600, 66345879600, 74493619200, 74493619200, 75657582000, 75657582000] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 34 5 16295479200 = 18623404800 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 34 5 0 18623404800 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 34 5 1 18623404800 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 34 5 2 18623404800 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 34 5 3 18623404800 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 34 5 4 18623404800 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 34 5 5 18623404800 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 34 5 6 18623404800 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 34 5 7 18623404800 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 34 5 8 18623404800 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 34 5 9 18623404800 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 34 5 10 18623404800 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 34 5 11 18623404800 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 34 5 12 18623404800 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 34 5 13 18623404800 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 34 5 14 18623404800 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 34 5 15 18623404800 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 34 5 16 18623404800 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 34 5 17 18623404800 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 34 5 18 18623404800 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 34 5 19 18623404800 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 34 5 20 18623404800 = true := by
  decide +kernel

theorem exactSample_34_5 :
    ramseyMaxGap ((34 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((18623404800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 34 5 (by decide) 18623404800 16295479200 ?_ witnessGap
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
