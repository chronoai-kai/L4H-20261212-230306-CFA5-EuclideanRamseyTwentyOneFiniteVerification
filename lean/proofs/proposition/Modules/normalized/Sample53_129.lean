import NatCertificate

private theorem witnessPoints :
    intSortedPoints (53 * maximumGapScale : ℕ) 21
      (129 * (maximumGapScale / 10) : ℕ) 16295479200 =
      [0, 0, 11872420560, 11872420560, 18390612240, 18390612240, 31426995600, 31426995600, 41902660800, 45161756640, 45161756640, 50981570640, 50981570640, 54939044160, 54939044160, 71234523360, 71234523360, 77054337360, 77054337360, 94048194240, 94048194240] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 53 129 16295479200 = 29331862560 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 53 129 0 29331862560 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 53 129 1 29331862560 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 53 129 2 29331862560 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 53 129 3 29331862560 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 53 129 4 29331862560 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 53 129 5 29331862560 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 53 129 6 29331862560 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 53 129 7 29331862560 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 53 129 8 29331862560 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 53 129 9 29331862560 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 53 129 10 29331862560 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 53 129 11 29331862560 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 53 129 12 29331862560 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 53 129 13 29331862560 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 53 129 14 29331862560 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 53 129 15 29331862560 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 53 129 16 29331862560 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 53 129 17 29331862560 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 53 129 18 29331862560 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 53 129 19 29331862560 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 53 129 20 29331862560 = true := by
  decide +kernel

theorem exactSample_53_129 :
    ramseyMaxGap ((53 : ℕ) : ℝ) 21 (((129 : ℕ) : ℝ)/10) =
      ((29331862560 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 53 129 (by decide) 29331862560 16295479200 ?_ witnessGap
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
