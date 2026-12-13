import NatCertificate

private theorem witnessPoints :
    intSortedPoints (10 * maximumGapScale : ℕ) 21
      (1 * (maximumGapScale / 10) : ℕ) 5587021440 =
      [0, 698377680, 698377680, 3491888400, 3491888400, 4423058640, 4423058640, 4655851200, 4655851200, 10242872640, 10242872640, 11174042880, 12803590800, 13967553600, 13967553600, 15829894080, 15829894080, 17459442000, 19321782480, 19321782480, 20485745280] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 10 1 5587021440 = 5587021440 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 10 1 0 5587021440 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 10 1 1 5587021440 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 10 1 2 5587021440 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 10 1 3 5587021440 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 10 1 4 5587021440 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 10 1 5 5587021440 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 10 1 6 5587021440 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 10 1 7 5587021440 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 10 1 8 5587021440 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 10 1 9 5587021440 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 10 1 10 5587021440 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 10 1 11 5587021440 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 10 1 12 5587021440 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 10 1 13 5587021440 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 10 1 14 5587021440 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 10 1 15 5587021440 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 10 1 16 5587021440 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 10 1 17 5587021440 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 10 1 18 5587021440 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 10 1 19 5587021440 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 10 1 20 5587021440 = true := by
  decide +kernel

theorem exactSample_10_1 :
    ramseyMaxGap ((10 : ℕ) : ℝ) 21 (((1 : ℕ) : ℝ)/10) =
      ((5587021440 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 10 1 (by decide) 5587021440 5587021440 ?_ witnessGap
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
