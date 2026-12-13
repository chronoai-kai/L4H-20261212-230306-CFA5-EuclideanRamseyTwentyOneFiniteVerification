import NatCertificate

private theorem witnessPoints :
    intSortedPoints (12 * maximumGapScale : ℕ) 21
      (1 * (maximumGapScale / 10) : ℕ) 7449361920 =
      [0, 1629547920, 1629547920, 2793510720, 3491888400, 3491888400, 3491888400, 9311702400, 9311702400, 12105213120, 12803590800, 13967553600, 13967553600, 16761064320, 16761064320, 17692234560, 20252952720, 20252952720, 22348085760, 25839974160, 25839974160] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 12 1 7449361920 = 5819814000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 12 1 0 5819814000 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 12 1 1 5819814000 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 12 1 2 5819814000 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 12 1 3 5819814000 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 12 1 4 5819814000 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 12 1 5 5819814000 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 12 1 6 5819814000 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 12 1 7 5819814000 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 12 1 8 5819814000 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 12 1 9 5819814000 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 12 1 10 5819814000 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 12 1 11 5819814000 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 12 1 12 5819814000 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 12 1 13 5819814000 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 12 1 14 5819814000 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 12 1 15 5819814000 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 12 1 16 5819814000 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 12 1 17 5819814000 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 12 1 18 5819814000 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 12 1 19 5819814000 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 12 1 20 5819814000 = true := by
  decide +kernel

theorem exactSample_12_1 :
    ramseyMaxGap ((12 : ℕ) : ℝ) 21 (((1 : ℕ) : ℝ)/10) =
      ((5819814000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 12 1 (by decide) 5819814000 7449361920 ?_ witnessGap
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
