import NatCertificate

private theorem witnessPoints :
    intSortedPoints (41 * maximumGapScale : ℕ) 21
      (66 * (maximumGapScale / 10) : ℕ) 56568592080 =
      [0, 232792560, 1163962800, 5121436320, 8613324720, 14433138720, 16295479200, 16761064320, 23512048560, 29331862560, 38410772400, 59827687920, 59827687920, 61922820960, 67509842400, 72165693600, 73795241520, 84969284400, 91254683520, 91953061200, 93117024000] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 41 66 56568592080 = 21416915520 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 41 66 0 21416915520 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 41 66 1 21416915520 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 41 66 2 21416915520 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 41 66 3 21416915520 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 41 66 4 21416915520 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 41 66 5 21416915520 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 41 66 6 21416915520 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 41 66 7 21416915520 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 41 66 8 21416915520 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 41 66 9 21416915520 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 41 66 10 21416915520 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 41 66 11 21416915520 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 41 66 12 21416915520 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 41 66 13 21416915520 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 41 66 14 21416915520 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 41 66 15 21416915520 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 41 66 16 21416915520 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 41 66 17 21416915520 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 41 66 18 21416915520 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 41 66 19 21416915520 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 41 66 20 21416915520 = true := by
  decide +kernel

theorem exactSample_41_66 :
    ramseyMaxGap ((41 : ℕ) : ℝ) 21 (((66 : ℕ) : ℝ)/10) =
      ((21416915520 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 41 66 (by decide) 21416915520 56568592080 ?_ witnessGap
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
