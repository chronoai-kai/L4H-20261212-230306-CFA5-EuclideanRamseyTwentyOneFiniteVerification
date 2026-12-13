import NatCertificate

private theorem witnessPoints :
    intSortedPoints (23 * maximumGapScale : ℕ) 21
      (56 * (maximumGapScale / 10) : ℕ) 6983776800 =
      [0, 0, 5587021440, 5587021440, 8380532160, 8380532160, 13967553600, 13967553600, 18623404800, 20020160160, 20020160160, 22348085760, 22348085760, 24210426240, 24210426240, 31194203040, 31194203040, 33522128640, 33522128640, 40971490560, 40971490560] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 23 56 6983776800 = 12570798240 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 23 56 0 12570798240 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 23 56 1 12570798240 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 23 56 2 12570798240 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 23 56 3 12570798240 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 23 56 4 12570798240 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 23 56 5 12570798240 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 23 56 6 12570798240 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 23 56 7 12570798240 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 23 56 8 12570798240 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 23 56 9 12570798240 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 23 56 10 12570798240 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 23 56 11 12570798240 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 23 56 12 12570798240 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 23 56 13 12570798240 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 23 56 14 12570798240 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 23 56 15 12570798240 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 23 56 16 12570798240 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 23 56 17 12570798240 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 23 56 18 12570798240 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 23 56 19 12570798240 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 23 56 20 12570798240 = true := by
  decide +kernel

theorem exactSample_23_56 :
    ramseyMaxGap ((23 : ℕ) : ℝ) 21 (((56 : ℕ) : ℝ)/10) =
      ((12570798240 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 23 56 (by decide) 12570798240 6983776800 ?_ witnessGap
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
