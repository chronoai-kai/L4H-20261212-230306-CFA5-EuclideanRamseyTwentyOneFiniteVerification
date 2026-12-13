import NatCertificate

private theorem witnessPoints :
    intSortedPoints (61 * maximumGapScale : ℕ) 21
      (8 * (maximumGapScale / 10) : ℕ) 91603872360 =
      [0, 0, 1280359080, 18739801080, 19787367600, 29797447680, 33754921200, 34569695160, 45045360360, 45627341760, 48537248760, 52611118560, 52960307400, 56452195800, 56568592080, 63435972600, 93349816560, 93349816560, 119538979560, 121052131200, 134437703400] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 61 8 91603872360 = 29913843960 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 61 8 0 29913843960 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 61 8 1 29913843960 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 61 8 2 29913843960 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 61 8 3 29913843960 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 61 8 4 29913843960 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 61 8 5 29913843960 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 61 8 6 29913843960 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 61 8 7 29913843960 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 61 8 8 29913843960 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 61 8 9 29913843960 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 61 8 10 29913843960 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 61 8 11 29913843960 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 61 8 12 29913843960 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 61 8 13 29913843960 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 61 8 14 29913843960 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 61 8 15 29913843960 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 61 8 16 29913843960 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 61 8 17 29913843960 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 61 8 18 29913843960 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 61 8 19 29913843960 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 61 8 20 29913843960 = true := by
  decide +kernel

theorem exactSample_61_8 :
    ramseyMaxGap ((61 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ)/10) =
      ((29913843960 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 61 8 (by decide) 29913843960 91603872360 ?_ witnessGap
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
