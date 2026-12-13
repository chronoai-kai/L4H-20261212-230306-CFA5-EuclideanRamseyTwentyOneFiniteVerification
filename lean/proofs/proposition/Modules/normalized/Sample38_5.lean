import NatCertificate

private theorem witnessPoints :
    intSortedPoints (38 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 16295479200 =
      [0, 4655851200, 4655851200, 5819814000, 5819814000, 24443218800, 24443218800, 29099070000, 33754921200, 33754921200, 37246809600, 37246809600, 51214363200, 60526065600, 60526065600, 66345879600, 66345879600, 71001730800, 74493619200, 74493619200, 79149470400] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 38 5 16295479200 = 18623404800 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 38 5 0 18623404800 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 38 5 1 18623404800 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 38 5 2 18623404800 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 38 5 3 18623404800 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 38 5 4 18623404800 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 38 5 5 18623404800 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 38 5 6 18623404800 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 38 5 7 18623404800 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 38 5 8 18623404800 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 38 5 9 18623404800 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 38 5 10 18623404800 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 38 5 11 18623404800 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 38 5 12 18623404800 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 38 5 13 18623404800 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 38 5 14 18623404800 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 38 5 15 18623404800 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 38 5 16 18623404800 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 38 5 17 18623404800 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 38 5 18 18623404800 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 38 5 19 18623404800 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 38 5 20 18623404800 = true := by
  decide +kernel

theorem exactSample_38_5 :
    ramseyMaxGap ((38 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((18623404800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 38 5 (by decide) 18623404800 16295479200 ?_ witnessGap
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
