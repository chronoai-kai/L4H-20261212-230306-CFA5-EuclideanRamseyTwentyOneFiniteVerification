import NatCertificate

private theorem witnessPoints :
    intSortedPoints (64 * maximumGapScale : ℕ) 21
      (11 * (maximumGapScale / 10) : ℕ) 68596207680 =
      [0, 0, 1551950400, 7061374320, 16373076720, 21416915520, 27624717120, 30651020400, 32280568320, 33754921200, 34763688960, 39962722800, 69139390320, 69139390320, 77830312560, 92185853760, 100876776000, 127492725360, 131605393920, 136571635200, 139287548400] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 64 11 68596207680 = 29176667520 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 64 11 0 29176667520 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 64 11 1 29176667520 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 64 11 2 29176667520 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 64 11 3 29176667520 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 64 11 4 29176667520 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 64 11 5 29176667520 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 64 11 6 29176667520 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 64 11 7 29176667520 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 64 11 8 29176667520 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 64 11 9 29176667520 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 64 11 10 29176667520 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 64 11 11 29176667520 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 64 11 12 29176667520 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 64 11 13 29176667520 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 64 11 14 29176667520 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 64 11 15 29176667520 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 64 11 16 29176667520 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 64 11 17 29176667520 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 64 11 18 29176667520 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 64 11 19 29176667520 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 64 11 20 29176667520 = true := by
  decide +kernel

theorem exactSample_64_11 :
    ramseyMaxGap ((64 : ℕ) : ℝ) 21 (((11 : ℕ) : ℝ)/10) =
      ((29176667520 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 64 11 (by decide) 29176667520 68596207680 ?_ witnessGap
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
