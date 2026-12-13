import NatCertificate

private theorem witnessPoints :
    intSortedPoints (58 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 34918884000 =
      [0, 15131516400, 15131516400, 18623404800, 19787367600, 24443218800, 24443218800, 51214363200, 51214363200, 60526065600, 66345879600, 74493619200, 74493619200, 88461172800, 88461172800, 93117024000, 98936838000, 103592689200, 111740428800, 131527796400, 131527796400] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 58 5 34918884000 = 26771144400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 58 5 0 26771144400 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 58 5 1 26771144400 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 58 5 2 26771144400 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 58 5 3 26771144400 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 58 5 4 26771144400 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 58 5 5 26771144400 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 58 5 6 26771144400 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 58 5 7 26771144400 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 58 5 8 26771144400 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 58 5 9 26771144400 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 58 5 10 26771144400 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 58 5 11 26771144400 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 58 5 12 26771144400 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 58 5 13 26771144400 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 58 5 14 26771144400 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 58 5 15 26771144400 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 58 5 16 26771144400 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 58 5 17 26771144400 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 58 5 18 26771144400 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 58 5 19 26771144400 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 58 5 20 26771144400 = true := by
  decide +kernel

theorem exactSample_58_5 :
    ramseyMaxGap ((58 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((26771144400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 58 5 (by decide) 26771144400 34918884000 ?_ witnessGap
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
