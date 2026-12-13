import NatCertificate

private theorem witnessPoints :
    intSortedPoints (52 * maximumGapScale : ℕ) 21
      (7 * (maximumGapScale / 10) : ℕ) 21416915520 =
      [0, 9311702400, 9311702400, 12338005680, 12338005680, 38410772400, 38410772400, 42135453360, 51447155760, 51447155760, 54939044160, 54939044160, 71700108480, 87530002560, 87530002560, 94280986800, 94280986800, 98005667760, 107084577600, 107084577600, 113602769280] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 52 7 21416915520 = 26072766720 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 52 7 0 26072766720 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 52 7 1 26072766720 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 52 7 2 26072766720 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 52 7 3 26072766720 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 52 7 4 26072766720 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 52 7 5 26072766720 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 52 7 6 26072766720 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 52 7 7 26072766720 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 52 7 8 26072766720 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 52 7 9 26072766720 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 52 7 10 26072766720 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 52 7 11 26072766720 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 52 7 12 26072766720 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 52 7 13 26072766720 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 52 7 14 26072766720 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 52 7 15 26072766720 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 52 7 16 26072766720 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 52 7 17 26072766720 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 52 7 18 26072766720 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 52 7 19 26072766720 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 52 7 20 26072766720 = true := by
  decide +kernel

theorem exactSample_52_7 :
    ramseyMaxGap ((52 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((26072766720 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 52 7 (by decide) 26072766720 21416915520 ?_ witnessGap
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
