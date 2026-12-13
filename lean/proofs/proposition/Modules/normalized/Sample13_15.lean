import NatCertificate

private theorem witnessPoints :
    intSortedPoints (13 * maximumGapScale : ℕ) 21
      (15 * (maximumGapScale / 10) : ℕ) 18124563600 =
      [0, 0, 1662804000, 3658168800, 4655851200, 4988412000, 5986094400, 7648898400, 7981459200, 8646580800, 10309384800, 13634992800, 14300114400, 14300114400, 21616452000, 22946695200, 24942060000, 25274620800, 26272303200, 26604864000, 29265350400] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 13 15 18124563600 = 7316337600 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 13 15 0 7316337600 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 13 15 1 7316337600 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 13 15 2 7316337600 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 13 15 3 7316337600 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 13 15 4 7316337600 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 13 15 5 7316337600 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 13 15 6 7316337600 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 13 15 7 7316337600 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 13 15 8 7316337600 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 13 15 9 7316337600 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 13 15 10 7316337600 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 13 15 11 7316337600 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 13 15 12 7316337600 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 13 15 13 7316337600 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 13 15 14 7316337600 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 13 15 15 7316337600 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 13 15 16 7316337600 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 13 15 17 7316337600 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 13 15 18 7316337600 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 13 15 19 7316337600 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 13 15 20 7316337600 = true := by
  decide +kernel

theorem exactSample_13_15 :
    ramseyMaxGap ((13 : ℕ) : ℝ) 21 (((15 : ℕ) : ℝ)/10) =
      ((7316337600 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 13 15 (by decide) 7316337600 18124563600 ?_ witnessGap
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
