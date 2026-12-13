import NatCertificate

private theorem witnessPoints :
    intSortedPoints (7 * maximumGapScale : ℕ) 21
      (1 * (maximumGapScale / 10) : ℕ) 11639628000 =
      [0, 0, 1163962800, 1163962800, 3259095840, 3259095840, 4423058640, 4423058640, 4888643760, 4888643760, 6052606560, 6052606560, 6750984240, 6750984240, 6983776800, 8380532160, 8380532160, 11872420560, 11872420560, 14898723840, 14898723840] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 7 1 11639628000 = 3491888400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 7 1 0 3491888400 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 7 1 1 3491888400 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 7 1 2 3491888400 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 7 1 3 3491888400 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 7 1 4 3491888400 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 7 1 5 3491888400 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 7 1 6 3491888400 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 7 1 7 3491888400 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 7 1 8 3491888400 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 7 1 9 3491888400 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 7 1 10 3491888400 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 7 1 11 3491888400 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 7 1 12 3491888400 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 7 1 13 3491888400 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 7 1 14 3491888400 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 7 1 15 3491888400 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 7 1 16 3491888400 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 7 1 17 3491888400 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 7 1 18 3491888400 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 7 1 19 3491888400 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 7 1 20 3491888400 = true := by
  decide +kernel

theorem exactSample_7_1 :
    ramseyMaxGap ((7 : ℕ) : ℝ) 21 (((1 : ℕ) : ℝ)/10) =
      ((3491888400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 7 1 (by decide) 3491888400 11639628000 ?_ witnessGap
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
