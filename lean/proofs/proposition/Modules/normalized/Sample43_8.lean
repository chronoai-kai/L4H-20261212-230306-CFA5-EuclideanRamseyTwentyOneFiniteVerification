import NatCertificate

private theorem witnessPoints :
    intSortedPoints (43 * maximumGapScale : ℕ) 21
      (8 * (maximumGapScale / 10) : ℕ) 57266969760 =
      [0, 8380532160, 8380532160, 11639628000, 11639628000, 23279256000, 23279256000, 34453298880, 34453298880, 40971490560, 41437075680, 41437075680, 41902660800, 41902660800, 45627341760, 45627341760, 67509842400, 67509842400, 78218300160, 89857928160, 89857928160] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 43 8 57266969760 = 21882500640 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 43 8 0 21882500640 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 43 8 1 21882500640 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 43 8 2 21882500640 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 43 8 3 21882500640 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 43 8 4 21882500640 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 43 8 5 21882500640 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 43 8 6 21882500640 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 43 8 7 21882500640 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 43 8 8 21882500640 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 43 8 9 21882500640 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 43 8 10 21882500640 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 43 8 11 21882500640 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 43 8 12 21882500640 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 43 8 13 21882500640 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 43 8 14 21882500640 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 43 8 15 21882500640 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 43 8 16 21882500640 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 43 8 17 21882500640 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 43 8 18 21882500640 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 43 8 19 21882500640 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 43 8 20 21882500640 = true := by
  decide +kernel

theorem exactSample_43_8 :
    ramseyMaxGap ((43 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ)/10) =
      ((21882500640 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 43 8 (by decide) 21882500640 57266969760 ?_ witnessGap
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
